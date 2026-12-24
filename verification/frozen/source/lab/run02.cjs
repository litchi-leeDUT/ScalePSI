'use strict';
// No packet capture files. Only public accounting, layout/stream hashes
// and checker verdicts are persisted. No statistics pooled across sizes.
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const {createHash,randomUUID}=require('node:crypto');
const {pair,expected}=require('./run01.cjs');
const {shape,fixtures,columns}=require('./columns02.cjs');
const {offline}=require('./offline02.cjs');
const {offline:previous}=require('./offline01.cjs');
const {execute}=require('../base/lab/protocol05.cjs');
const {demand}=require('../base/lab/inspect06.cjs');
const {fixture,input}=require('../base/lab/config05.cjs');
const {envelope,verify}=require('../base/lab/verifier08.cjs');
const hash=x=>createHash('sha256').update(x).digest('hex');
const sum=xs=>xs.reduce((a,x)=>a+x,0),roles=['A','B'],peer=p=>p==='A'?'B':'A';
const n=8,overlap=3,caps=[1,2],D=229;
const ctx=(batch,mode)=>hash('ScalePSI36/round02/'+batch+'/'+mode);
const inputs=()=>roles.map(role=>fixture({role,n,overlap,seed:hash('ScalePSI36/synthetic/8/3')}));
const modes=['previous','direct','checked'];

// Derive sent lengths separately from the endpoint generation code.
function layout(mode,capacities=caps){
  const prior=expected('internal');
  if(mode==='previous')return prior;
  const rows=prior.filter(r=>r.phase==='setup');
  let phase='correlation';
  const add=(tag,role,len)=>rows.push({phase,tag,role,len});
  const both=(tag,len)=>roles.forEach(p=>add(tag,p,len));
  function ext(id,V,coords,j=0){
    const H=peer(V),t=id?'v2/'+id+'/fixed/'+V+'/'+j+'/':'ext/'+V+'/';
    const start=id?t:'base/'+V+'/';
    add(start+'S',H,4224);add(start+'R',V,4224);
    for(let i=0;i<4;i++)add(t+'U'+i,H,32*(16+Math.ceil(coords/8)));
    add(t+'challenge',V,32);add(t+'proof',H,32);both(t+'accepted',32);
  }
  if(['repeated','shared'].includes(mode)){
    const {count,chains,single}=shape(capacities,D,mode==='shared');
    const cap=Math.floor(900000/128);
    for(const p of roles)for(let j=0;j*cap<count[p];j++)
      ext('old/direct/'+j,peer(p),128*Math.min(cap,count[p]-j*cap));
    for(let j=0;j*cap*128<count.bits;j++)
      ext('old/orbit','B',Math.min(128*cap,count.bits-j*128*cap),j);
    both('ports',32);
    phase='preprocess';
    const each=fn=>capacities.forEach((c,i)=>fn('old/g'+i+'/','g'+i+'/',c,i));
    const coin=t=>{both(t+'/commit',32);both(t+'/open',32);};
    each((t,_,c,i)=>{add(t+'b','B',16*D);if(!single||i===0)add(t+'key','B',16);});
    each((t,g)=>{coin(t+'project');add(g+'seal','A',32);});
    each((t,g,c)=>{coin(t+'shift');add(t+'t0','B',16*D*(c+1));});
    each((t,g,c)=>{
      add(g+'left','A',32+16*(D+c*(chains.length+D-1)));
      add(t+'s','A',16*D*(c+1));add(t+'inverse','A',16*c);
      coin(t+'lambda');add(t+'z','A',16*D);
      both(t+'column/MAC.digest',32);both(t+'column/MAC.salt',32);
      add(t+'powers/rho','B',16);add(t+'powers/proof','A',32);
    });
    return rows;
  }
  const {rot,cot}=demand(n),extra=mode==='checked'?128:0;
  for(const V of roles){
    const widths=cot.filter(([t,v])=>v===V&&!/\/(field|alpha|beta)$/.test(t));
    const bits=old=>sum(widths.filter(([t])=>t.startsWith('old/')===old).map(x=>x[2]));
    ext('',V,bits(false)+extra+(V==='A'?rot:0));
    ext('old/bits',V,bits(true)+extra);
  }
  for(const [name,V,m] of cot){
    const [id,kind,type]=name.split('/');
    if(!type&&id!=='tree0')ext(id+'/'+kind+'/0',V,m);
    else if(type==='field'){
      if(extra&&id==='new')add('cot/anchor/'+V,V,2048);
      ext(id+'/'+mode+'/0',V,m+extra);
      if(extra){
        const t='vf/'+id+'/'+V+'/0/';
        add(t+'e',V,16);add(t+'d',peer(V),16);add(t+'digest',peer(V),32);add(t+'answer',V,16);
      }
    }else if(id!=='old')add('cot/'+name,V,16*m);
  }
  both('ports',32);
  return rows.concat(prior.filter(r=>['preprocess','online'].includes(r.phase)));
}
function bill(mode){
  const {extended,cot,rot}=demand(n);
  const matrix=16*(extended.A+extended.B);
  const adjusted=sum(cot.filter(([t])=>!t.startsWith('old/A/')&&!t.startsWith('old/B/')&&
    (mode==='previous'||!t.match(/\/(alpha|beta|field)$/))).map(x=>x[2]));
  assert(matrix>=16*(adjusted+rot));
  const main=2048*(3*n*(n+1)+2*n+2);
  const extra=mode==='checked'?4*(2048+80)+2*(2048+4096):0;
  return {main,other:matrix+16*adjusted-main,extra,calls:10624*(mode==='previous'?4:12),sync:64};
}
async function bucket(batch,mode){
  const context=ctx(batch,mode),data=inputs();
  const {results,frames,public:rec}=await pair(context,io=>execute(io,input(data[roles.indexOf(io.role)],n),
    mode==='previous'?previous:(...xs)=>offline(...xs,mode)));
  assert.deepEqual(frames,layout(mode));
  const job={kind:'candidate',context,sid:rec.sid,n,overlap};
  const sends=Object.fromEntries(roles.map((role,i)=>{
    const d=results[i].delivery;
    try{return [role,envelope(job,role,d)];}finally{d.fill(0);}
  }));
  const {ns,...verdict}=verify(job,{A:data[0],B:data[1]},sends);
  assert(verdict.authenticated&&verdict.correct);
  return {mode,context,n,overlap,inputs:data.map(hash),...rec,generation:bill(mode),verdict};
}
function review({batch,buckets,tables},large=false){
  const sizes=large?[65,64]:caps;
  assert.match(batch,/^[0-9a-f-]{36}$/);
  assert.deepEqual(buckets.map(x=>x.mode),large?[]:modes);
  assert.deepEqual(tables.map(x=>x.mode),['repeated','shared']);
  const all=buckets.concat(tables);
  assert.equal(new Set(all.map(r=>r.sid)).size,all.length);
  for(const x of all){
    assert.match(x.sid,/^[0-9a-f]{64}$/);
    assert.equal(x.context,ctx(batch,x.mode));
    const rows=layout(x.mode,sizes);
    assert.equal(x.layout,hash(JSON.stringify(rows)));
    assert.equal(x.frames,rows.length);
    assert.equal(x.total,sum(rows.map(r=>16+r.tag.length+r.len)));
    const phases=Array.from(new Set(rows.map(r=>r.phase)));
    assert.deepEqual(Object.keys(x.counts),phases);
    assert.deepEqual(x.streams.map(s=>s.phase),phases);
    for(const s of x.streams){
      for(const d of [s.sent,s.received])assert.match(d,/^[0-9a-f]{64}$/);
      const v=rows.filter(r=>r.phase===s.phase);
      const [A,B]=roles.map(p=>sum(v.filter(r=>r.role===p).map(r=>16+r.tag.length+r.len)));
      const payload=sum(v.map(r=>r.len));
      assert.deepEqual(x.counts[s.phase],{A,B,total:A+B,payload,headers:A+B-payload,frames:v.length});
    }
  }
  for(const x of buckets){
    assert.deepEqual([x.n,x.overlap,x.inputs],[n,overlap,inputs().map(hash)]);
    assert.deepEqual(x.verdict,{correct:true,authenticated:true,values:n,tags:n,shareBytes:544,toChecker:688});
    assert.deepEqual(x.generation,bill(x.mode));
    assert.equal(sum(Object.values(x.generation)),x.counts.correlation.payload);
  }
  for(const x of tables){
    const p=shape(sizes,D,x.mode==='shared');
    assert.deepEqual([x.caps,x.D,x.count,x.binds,x.locks,x.products],
      [sizes,D,p.count,p.single?1:sizes.length,p.L,p.N*D]);
  }
  assert.equal(tables[0].total-tables[1].total,2048+16+16+'old/g1/key'.length);
}
async function run(large=false){
  const sizes=large?[65,64]:caps;
  const batch=randomUUID(),buckets=[],tables=[];
  if(!large)for(const mode of modes)buckets.push(await bucket(batch,mode));
  const raw=fixtures(shape(sizes,D,false));
  for(const mode of ['repeated','shared']){
    const x=await columns(ctx(batch,mode),shape(sizes,D,mode==='shared'),raw);
    tables.push({mode,...x});
  }
  return {scope:'single-process synthetic MessageChannel; tables start after raw trees',batch,buckets,tables};
}
module.exports={run,review,layout,bill};
if(require.main===module)(async()=>{
  const large=process.argv[2]==='--large';
  const file=path.join(__dirname,large?'large02.json':'run02.json'),arg=process.argv[large?3:2];
  assert([undefined,'--record','--check'].includes(arg));
  const data=arg==='--check'?JSON.parse(fs.readFileSync(file,'utf8')):await run(large);
  review(data,large);
  if(arg==='--record')fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n',{flag:'wx'});
  console.log(JSON.stringify({batch:data.batch,reviewOnly:arg==='--check',
    rows:data.buckets.concat(data.tables).map(({mode,frames,total,counts})=>
      ({mode,frames,total,stages:Object.values(counts).map(p=>p.total)}))}));
})().catch(e=>{console.error(e);process.exitCode=1;});
