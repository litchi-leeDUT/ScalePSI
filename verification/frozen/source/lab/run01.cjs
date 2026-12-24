'use strict';
// Local byte experiment only. The harness sees both test outputs, and in
// the single-row test both sets of pads. No private state is recorded.
const assert=require('node:assert/strict');
const {randomBytes,randomUUID,createHash}=require('node:crypto');
const {MessageChannel}=require('node:worker_threads');
const fs=require('node:fs'),path=require('node:path');
const {MemoryChannel}=require('../base/lab/worker09.cjs');
const {offline:dense}=require('../base/lab/offline09.cjs');
const {offline:internal}=require('./offline01.cjs');
const {fixed}=require('./fixed01.cjs');
const {phases,fixture,input}=require('../base/lab/config05.cjs');
const {decode}=require('../base/lab/field02.cjs');
const {execute}=require('../base/lab/protocol05.cjs');
const {extend,correlated}=require('../base/lab/ot09.cjs');
const {grouped}=require('../base/lab/fold09.cjs');
const {orbits,checkRow}=require('../base/lab/orbit10.cjs');
const {demand,manifest}=require('../base/lab/inspect06.cjs');
const {envelope,verify}=require('../base/lab/verifier08.cjs');
const hash=s=>createHash('sha256').update(s).digest('hex');
const word=()=>decode(randomBytes(16),1)[0];
const roles=['A','B'],sum=xs=>xs.reduce((a,b)=>a+b,0);
const n=8;
class Meter extends MemoryChannel {
  constructor(...args){
    super(...args);
    this.frames=[];
    this.fold09=(_,t,c,w)=>grouped(t,c,w);
  }
  async frame(tag,role,len,data){
    const b=await super.frame(tag,role,len,data);
    this.frames.push({phase:phases[this.phase],tag,role,len});
    return b;
  }
}
async function pair(context,fn){
  const {port1,port2}=new MessageChannel();
  const A=new Meter('A',port1),B=new Meter('B',port2);
  try{
    const results=await Promise.all([A,B].map(async io=>{
      await io.setup(context);
      const out=await fn(io);
      io.checkpoint();
      return out;
    }));
    assert.equal(A.sid,B.sid);
    assert.deepEqual(A.frames,B.frames);
    assert.deepEqual(A.sent,B.received);assert.deepEqual(B.sent,A.received);
    assert.equal(A.written,B.read);assert.equal(B.written,A.read);
    for(const [i,s] of A.streams.entries()){
      assert.equal(s.sent,B.streams[i].received);
      assert.equal(s.received,B.streams[i].sent);
    }
    const counts={};
    for(const p of phases.slice(0,A.streams.length)){
      const f=A.frames.filter(r=>r.phase===p);
      const payload=sum(f.map(r=>r.len)),headers=sum(f.map(r=>16+r.tag.length));
      const a=A.sent[p],b=B.sent[p];
      assert.equal(payload+headers,a+b);
      assert.equal(a,sum(f.filter(r=>r.role==='A').map(r=>16+r.tag.length+r.len)));
      counts[p]={A:a,B:b,total:a+b,payload,headers,frames:f.length};
    }
    return {results,frames:A.frames,public:{sid:A.sid,layout:hash(JSON.stringify(A.frames)),
      counts,frames:A.serial,total:A.written+B.written,streams:A.streams}};
  }finally{port1.close();port2.close();}
}

// Predict the full schedule independently from the archived inspector.
// Splitting the two directions into ROT and W pools adds two checks.
function expected(mode){
  const old=manifest(n).map(({phase,tag,role,len})=>({phase,tag,role,len}));
  if(mode==='dense')return old;
  const {cot,extended}=demand(n);
  const rows=old.filter(x=>x.phase==='setup');
  const add=(tag,role,len)=>rows.push({phase:'correlation',tag,role,len});
  for(const s of roles){
    const h=s==='A'?'B':'A';
    const m=sum(cot.filter(([name,r])=>s===r&&name.startsWith('old/'+h+'/')).map(x=>x[2]));
    for(const w of [false,true]){
      const width=16+Math.ceil((w?m:extended[s]-m)/8);
      const pre=w?'fixed/'+s+'/0/':'ext/'+s+'/';
      const base=w?pre:'base/'+s+'/';
      add(base+'S',h,4224);add(base+'R',s,4224);
      for(let j=0;j<4;j++)add(pre+'U'+j,h,width*32);
      add(pre+'challenge',s,32);add(pre+'proof',h,32);
      for(const r of roles)add(pre+'accepted',r,32);
    }
  }
  return rows.concat(old.filter(x=>!['setup','correlation'].includes(x.phase)||
    x.tag==='ports'||(x.tag.startsWith('cot/')&&!/^cot\/old\/[AB]\//.test(x.tag))));
}
function generation(mode,record){
  const {extended,cot,rot}=demand(n);
  const coords=extended.A+extended.B;
  const fixedCount=mode==='dense'?0:sum(cot.filter(([tag])=>/^old\/[AB]\//.test(tag)).map(x=>x[2]));
  const mainCoords=128*(3*n*(n+1)+2*n+2);
  const matrix=16*coords,adjust=16*(coords-rot-fixedCount);
  const main=mainCoords*(mode==='dense'?32:16);
  const other=matrix+adjust-main;
  const calls=mode==='dense'?2:4;
  const payload=main+other+10624*calls+64;
  assert.equal(payload,record.counts.correlation.payload);
  return {coords,fixedCount,main,other,matrix,adjust,callPayload:10624*calls,portConfirm:64};
}
async function bucket(mode,overlap,batch){
  const seed=hash('ScalePSI36/synthetic/8/'+overlap);
  const inputs=Object.fromEntries(roles.map(role=>[role,fixture({n,role,overlap,seed})]));
  const context=hash([batch,mode,'bucket',n,overlap].join('/'));
  const result=await pair(context,io=>execute(io,input(inputs[io.role],n),mode==='dense'?dense:internal));
  const {results,frames,public:record}=result;
  assert.deepEqual(frames,expected(mode));
  const job={kind:'candidate',context,sid:record.sid,n,overlap};
  const deliveries=Object.fromEntries(roles.map((p,i)=>{
    const d=results[i].delivery;
    try{return [p,envelope(job,p,d)];}finally{d.fill(0);}
  }));
  const {ns,...verdict}=verify(job,inputs,deliveries);
  assert(verdict.correct&&verdict.authenticated);
  return {mode,n,D:n,overlap,context,inputs:roles.map(r=>hash(inputs[r])),
    ...record,generation:generation(mode,record),verdict};
}

async function row(mode,batch,root){
  const d=229,count=128*orbits(d).length;
  const context=hash([batch,mode,'row',d].join('/')),key=word();
  const {results,public:record}=await pair(context,async io=>{
    io.advance('correlation');
    const k=io.role==='B'?key:undefined;
    let lines;
    if(mode==='dense'){
      const pool=await extend(io,'B',count);
      lines=await correlated(io,pool,'B','orbit10',count,1,k);
      pool.exhaust();
    }else{
      const pool=await fixed(io,'B',count,k);
      lines=pool.take(count,1);pool.exhaust();
    }
    await io.agree('ports');
    return lines;
  });
  const checked=checkRow(d,root,key,...results);
  const main=count*(mode==='dense'?32:16);
  assert.equal(record.counts.correlation.payload,main+10624+64);
  return {mode,d,context,...record,main,...checked};
}
async function experiment(){
  const batch=randomUUID();
  const buckets=[];
  for(const [mode,overlap] of [['dense',3],['internal',3],['internal',0],['internal',8]])
    buckets.push(await bucket(mode,overlap,batch));
  let root;do{root=word();}while(!root);
  const rows=[];
  for(const mode of ['dense','internal'])rows.push(await row(mode,batch,root));
  const record={scope:'round11 single process MessageChannel, synthetic, honest execution',batch,buckets,rows};
  review(record);
  return record;
}
function review({batch,buckets,rows}){
  assert.match(batch,/^[a-f0-9-]{36}$/);
  assert.deepEqual(buckets.map(r=>[r.mode,r.n,r.D,r.overlap]),
    [['dense',8,8,3],['internal',8,8,3],['internal',8,8,0],['internal',8,8,8]]);
  assert.deepEqual(rows.map(r=>[r.mode,r.d,r.coordinates,r.degrees,r.representatives]),
    [['dense',229,14720,229,115],['internal',229,14720,229,115]]);
  const all=buckets.concat(rows);
  assert.equal(new Set(all.map(x=>x.sid)).size,all.length);
  for(const x of all){
    assert.match(x.sid,/^[0-9a-f]{64}$/);
    const stages=Object.values(x.counts);
    assert.equal(x.total,sum(stages.map(p=>p.total)));
    assert.equal(x.frames,sum(stages.map(p=>p.frames)));
    assert.equal(x.streams.length,stages.length);
    assert.deepEqual(x.streams.map(s=>s.phase),Object.keys(x.counts));
    for(const s of x.streams)for(const d of ['sent','received'])assert.match(s[d],/^[a-f0-9]{64}$/);
    for(const p of stages){
      assert.equal(p.total,p.A+p.B);
      assert.equal(p.total,p.payload+p.headers);
    }
  }
  const [a,b]=buckets;
  assert.deepEqual(a.inputs,b.inputs);
  assert.equal(a.total,10155529);
  for(const x of buckets){
    assert.equal(x.context,hash([batch,x.mode,'bucket',n,x.overlap].join('/')));
    const seed=hash('ScalePSI36/synthetic/8/'+x.overlap);
    assert.deepEqual(x.inputs,roles.map(role=>hash(fixture({n,role,overlap:x.overlap,seed}))));
    assert.deepEqual(x.verdict,{correct:true,authenticated:true,values:n,tags:n,shareBytes:544,toChecker:688});
    assert.deepEqual(generation(x.mode,x),x.generation);
    const frames=expected(x.mode);
    assert.equal(x.layout,hash(JSON.stringify(frames)));
    for(const p of phases){
      const stage=frames.filter(f=>f.phase===p);
      assert.equal(stage.length,x.counts[p].frames);
      assert.equal(sum(stage.map(f=>f.len)),x.counts[p].payload);
      if(p!=='correlation')assert.deepEqual(x.counts[p],a.counts[p]);
      for(const r of roles)assert.equal(x.counts[p][r],
        sum(frames.filter(f=>f.phase===p&&f.role===r).map(f=>16+f.tag.length+f.len)));
    }
    if(x.mode==='internal')assert.deepEqual(x.counts,b.counts);
  }
  assert.equal(a.total-b.total,16*b.generation.fixedCount-2*10624+
    a.counts.correlation.headers-b.counts.correlation.headers);
  for(const x of rows){
    assert.equal(x.context,hash([batch,x.mode,'row',229].join('/')));
    const legacy=x.mode==='dense',pre=legacy?'ext/B/':'fixed/B/0/';
    const base=legacy?'base/B/':pre;
    const frames=expected('dense').filter(r=>r.phase==='setup');
    const add=(tag,role,len)=>frames.push({phase:'correlation',tag,role,len});
    add(base+'S','A',4224);add(base+'R','B',4224);
    for(let j=0;j<4;j++)add(pre+'U'+j,'A',32*(14720/8+16));
    add(pre+'challenge','B',32);add(pre+'proof','A',32);
    for(const r of roles)add(pre+'accepted',r,32);
    if(legacy)add('cot/orbit10','B',16*14720);
    for(const r of roles)add('ports',r,32);
    assert.equal(x.layout,hash(JSON.stringify(frames)));
    assert.equal(x.frames,frames.length);
    for(const phase of ['setup','correlation'])for(const p of roles)
      assert.equal(x.counts[phase][p],sum(frames.filter(f=>f.phase===phase&&f.role===p)
        .map(f=>16+f.tag.length+f.len)));
    assert.equal(x.main,14720*(legacy?32:16));
    assert.equal(x.offsetBytes,1840);
    assert.equal(x.counts.setup.total,276);
    assert.equal(x.counts.correlation.payload,10624+64+x.main);
  }
  assert.equal(rows[0].counts.correlation.total,482059);
}
module.exports={pair,expected,experiment,review};
if(require.main===module)(async()=>{
  const file=path.join(__dirname,'run01.json'),arg=process.argv[2];
  assert([undefined,'--record','--check'].includes(arg));
  const data=arg==='--check'?JSON.parse(fs.readFileSync(file,'utf8')):await experiment();
  review(data);
  if(arg==='--record')fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n',{flag:'wx'});
  console.log(JSON.stringify({batch:data.batch,reviewOnly:arg==='--check',
    runs:data.buckets.concat(data.rows).map(({n,d,mode,overlap,frames,total,counts})=>
      ({n,d,mode,overlap,frames,total,phases:Object.values(counts).map(x=>x.total)}))},null,2));
})().catch(e=>{console.error(e);process.exitCode=1;});
