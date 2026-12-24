'use strict';
// Two endpoint states and a separate delivery verifier. Store public counts
// and verdicts only. The old implementation is executed on fresh randomness.
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const {createHash,randomUUID}=require('node:crypto');
const {pair}=require('./run01.cjs');
const prior=require('./run02.cjs');
const old=require('./columns02.cjs');
const {shape,columns}=require('./columns03.cjs');
const {offline}=require('./offline03.cjs');
const {offline:before}=require('./offline02.cjs');
const {execute}=require('../base/lab/protocol05.cjs');
const {fixture,input}=require('../base/lab/config05.cjs');
const {envelope,verify}=require('../base/lab/verifier08.cjs');
const {charge}=require('../v36/batch03.cjs');
const hash=x=>createHash('sha256').update(x).digest('hex');
const sum=xs=>xs.reduce((a,b)=>a+b,0),roles=['A','B'],peer=p=>p==='A'?'B':'A';
const n=8,D=229;
const ctx=(batch,mode)=>hash('ScalePSI36/round03/'+batch+'/'+mode);
const inputs=overlap=>roles.map(role=>fixture({role,n,overlap,seed:hash('ScalePSI36/synthetic/8/'+overlap)}));
const buckets=['direct','flat2','flat3','flat2-zero','flat2-all'];
const tables=['shared','orbit3','flat3','flat2'];
function params(mode,caps){
  const g=mode.startsWith('flat2')?2:3,orbit=mode==='orbit3';
  const N=sum(caps),K=caps.length,d=K===1?n:D,L=(K+N)*d;
  const count={A:d*K+N*(orbit?58:d)+L+N+K,B:d*K+1+L,bits:orbit?57*128*N:0};
  return {g,count,orbit,overlap:mode.endsWith('-zero')?0:mode.endsWith('-all')?n:3};
}
function layout(mode,caps){
  const single=caps.length===1,base=prior.layout(single?'direct':'shared',caps);
  if(['shared','direct'].includes(mode))return base;
  const {g,count,orbit}=params(mode,caps);
  const rows=base.filter(r=>r.phase==='setup');
  if(single)for(const row of base.filter(r=>r.phase==='correlation'&&r.tag!=='ports')){
    const delta=/^v2\/old\/direct\/0\/fixed\/([AB])\/0\/U/.test(row.tag)?512*count[row.role]:0;
    rows.push({...row,len:row.len-delta});
  }
  const add=(tag,role,len)=>rows.push({phase:'correlation',tag,role,len});
  for(const H of roles)for(let j=0;j*50000<count[H];j++){
    const V=peer(H),t='p3/'+H+'/'+g+'/'+j+'/';
    const size=Math.min(count[H]-50000*j,50000);
    for(const [name,p,k] of [['tree',H,248*g],['anchor',V,128]]){
      const pre='v2/'+t+name+'/fixed/'+p+'/0/';
      add(pre+'S',peer(p),4224);add(pre+'R',p,4224);
      for(let j=0;j<4;j++)add(pre+'U'+j,peer(p),32*(16+k/8));
      add(pre+'challenge',p,32);add(pre+'proof',peer(p),32);
      for(const r of roles)add(pre+'accepted',r,32);
    }
    add(t+'code',V,1935*g);
    add(t+'path',H,3472*g+(31*g-16)*(size+65));
    add(t+'seed',V,32);add(t+'fold',H,64*(16+31*g));
    add(t+'mix',V,16*g);add(t+'d',H,16);add(t+'digest',H,32);add(t+'answer',V,16);
  }
  for(const r of base){
    if(r.phase==='setup')continue;
    if(r.phase==='correlation'){
      if(r.tag==='ports'||(orbit&&r.tag.startsWith('v2/old/orbit/')))rows.push(r);
      continue;
    }
    if(single){
      rows.push({...r,tag:r.tag.replace('table/','g0/').replace('g0/raw/','g0/column/').replace('g0/power/','g0/powers/')});
    }else{
      const left=/^g(\d+)\/left$/.exec(r.tag);
      rows.push({...r,len:r.len+(left&&!orbit?16*114*caps[+left[1]]:0)});
    }
  }
  return rows;
}
function bill(mode,caps){
  const single=caps.length===1;
  if(mode==='direct')return prior.bill(mode);
  if(mode==='shared'){
    const {count}=old.shape(caps,D,true);
    return {main:2048*(count.A+count.B)+16*count.bits,other:0,extra:0,sync:64,
      calls:10624*(Math.ceil(count.A/7031)+Math.ceil(count.B/7031)+Math.ceil(count.bits/(7031*128)))};
  }
  const {g,count}=params(mode,caps),x=charge(count,g);
  return {main:x.main.total+16*count.bits,other:single?prior.bill('direct').other:0,
    extra:x.adjust.total,sync:64,calls:x.calls.total+10624*((single?12:0)+Math.ceil(count.bits/(7031*128)))};
}
async function bucket(batch,mode){
  const caps=[n],{g,overlap}=params(mode,caps);
  const context=ctx(batch,'bucket/'+mode),data=inputs(overlap);
  const {results,frames,public:rec}=await pair(context,io=>execute(io,input(data[roles.indexOf(io.role)],n),
    mode==='direct'?before:(...xs)=>offline(...xs,g)));
  assert.deepEqual(frames,layout(mode,caps));
  const job={kind:'candidate',context,sid:rec.sid,n,overlap};
  const sends=Object.fromEntries(roles.map((role,i)=>{
    const d=results[i].delivery;
    try{return [role,envelope(job,role,d)];}finally{d.fill(0);}
  }));
  const {ns,...verdict}=verify(job,{A:data[0],B:data[1]},sends);
  assert(verdict.authenticated&&verdict.correct);
  return {mode,context,n,overlap,inputs:data.map(hash),...rec,generation:bill(mode,caps),verdict};
}
function review(data,large=false){
  const caps=large?[65,64]:[1,2],{batch}=data;
  assert.match(batch,/^[0-9a-f-]{36}$/);
  assert.deepEqual(data.buckets.map(x=>x.mode),large?[]:buckets);
  assert.deepEqual(data.tables.map(x=>x.mode),tables);
  const ids=new Set();
  for(const [kind,group] of [['bucket',data.buckets],['table',data.tables]])for(const x of group){
    const single=kind==='bucket',sizes=single?[n]:caps;
    assert.match(x.sid,/^[0-9a-f]{64}$/);assert(!ids.has(x.sid));ids.add(x.sid);
    assert.equal(x.context,ctx(batch,kind+'/'+x.mode));
    const rows=layout(x.mode,sizes);
    assert.equal(x.layout,hash(JSON.stringify(rows)),x.mode+' layout');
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
    assert.deepEqual(x.generation,bill(x.mode,sizes));
    assert.equal(sum(Object.values(x.generation)),x.counts.correlation.payload);
    if(single){
      const {overlap}=params(x.mode,sizes);
      assert.deepEqual([x.n,x.overlap,x.inputs],[n,overlap,inputs(overlap).map(hash)]);
      assert.deepEqual(x.verdict,{correct:true,authenticated:true,values:n,tags:n,shareBytes:544,toChecker:688});
    }else{
      const N=sum(caps),count=x.mode==='shared'?old.shape(caps,D,true).count:params(x.mode,caps).count;
      assert.deepEqual([x.caps,x.D,x.count,x.binds,x.locks,x.products],
        [caps,D,count,1,D*(N+2),D*N]);
      if(x.mode!=='shared')assert.equal(x.evaluations,N);
    }
  }
}
async function run(large=false){
  const caps=large?[65,64]:[1,2],batch=randomUUID();
  const data={scope:'local MessageChannel. Tables start at raw columns, without trees or online traffic.',
    batch,buckets:[],tables:[]};
  if(!large)for(const mode of buckets)data.buckets.push(await bucket(batch,mode));
  const raw=old.fixtures(old.shape(caps,D,true));
  for(const mode of tables){
    const {g,orbit}=params(mode,caps),context=ctx(batch,'table/'+mode);
    const x=mode==='shared'?await old.columns(context,old.shape(caps,D,true),raw):
      await columns(context,shape(caps,D,orbit?'orbit':'flat',g),raw);
    data.tables.push({mode,...x,generation:bill(mode,caps)});
  }
  return data;
}
module.exports={run,review,layout,bill};
if(require.main===module)(async()=>{
  const large=process.argv[2]==='--large';
  const file=path.join(__dirname,large?'large03.json':'run03.json'),arg=process.argv[large?3:2];
  assert([undefined,'--record','--check'].includes(arg));
  const data=arg==='--check'?JSON.parse(fs.readFileSync(file,'utf8')):await run(large);
  review(data,large);
  if(arg==='--record')fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n',{flag:'wx'});
  console.log(data.batch,arg==='--check'?'review':'fresh');
  console.table(data.buckets.concat(data.tables).map(({mode,frames,total,counts})=>
    ({mode,frames,total,...Object.fromEntries(Object.entries(counts).map(([k,p])=>[k,p.total]))})));
})().catch(e=>{console.error(e);process.exitCode=1;});
