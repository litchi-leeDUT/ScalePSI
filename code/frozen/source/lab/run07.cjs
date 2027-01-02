'use strict';
const assert=require('node:assert/strict');
const {randomUUID,createHash}=require('node:crypto');
const path=require('node:path'),fs=require('node:fs');
const {pair}=require('./run01.cjs');
const {offline,plan}=require('./offline06.cjs');
const {schedule:prior}=require('./run06.cjs');
const {generate,exchange}=require('./barrier07.cjs');
const {fixture,input}=require('../base/lab/config05.cjs');
const {execute}=require('../base/lab/protocol05.cjs');
const {envelope,verify}=require('../base/lab/verifier08.cjs');
const hash=x=>createHash('sha256').update(x).digest('hex');
const n=8,roles=['A','B'];
const fixtureFor=o=>roles.map(role=>fixture({role,n,overlap:o,seed:hash('ScalePSI36/synthetic/8/'+o)}));
const context=(batch,p)=>hash('ScalePSI36/07/'+batch+'/'+JSON.stringify(p));
const plans=[3,0,3,8,3].flatMap((overlap,i)=>(i%2?[7,6]:[6,7]).map(version=>
  ({pair:i+1,rg:1,overlap,version}))).concat([6,7].map(version=>({pair:6,rg:2,overlap:3,version})));
function schedule({rg,version}){
  const {frames,bill}=prior({mode:'after',g:2,rg});
  if(version===6)return {frames,bill};
  const out=[];
  for(const f of frames){
    if(/^v2\/[56]\/.*\/(seal|nonce|open)$/.test(f.tag))continue;
    if(f.tag==='r6/old/A/input/image')out.push(...exchange);
    out.push({...f,tag:f.tag.replace(/^v2\/[56]\//,'v2/7/')});
  }
  const b=plan(n).items.length;
  assert.equal(out.length,frames.length-3*(b-1));
  return {frames:out,bill:{...bill,extra:bill.extra-96*(b-1)}};
}
async function run(){
  const batch=randomUUID(),runs=[];
  for(const p of plans){
    const ctx=context(batch,p),data=fixtureFor(p.overlap),{frames,bill}=schedule(p);
    const rec=await pair(ctx,io=>execute(io,input(data[roles.indexOf(io.role)],n),
      (...args)=>offline(...args,2,p.rg,p.version===7?generate:undefined)));
    assert.deepEqual(rec.frames,frames);
    const job={context:ctx,kind:'candidate',n,sid:rec.public.sid,overlap:p.overlap};
    const deliveries={};
    for(const [i,r] of roles.entries()){
      const a=rec.results[i].delivery;
      try{deliveries[r]=envelope(job,r,a);}finally{a.fill(0);}
    }
    const {ns,...verdict}=verify(job,{A:data[0],B:data[1]},deliveries);
    runs.push({plan:p,context:ctx,...rec.public,bill,inputs:data.map(hash),verdict});
  }
  return {batch,node:process.version,openssl:process.versions.openssl,
    scope:'MessageChannel, single process, 8 keys, one bucket, new tapes per run',runs};
}
const sum=(rows,f)=>rows.reduce((s,x)=>s+f(x),0);
function review(data){
  assert.match(data.batch,/^[0-9a-f-]{36}$/);
  assert.deepEqual(data.runs.map(x=>x.plan),plans);
  const ids=new Set();
  for(const [i,r] of data.runs.entries()){
    const p=r.plan,{frames,bill}=schedule(p);
    assert.equal(r.context,context(data.batch,p));
    assert.match(r.sid,/^[0-9a-f]{64}$/);
    assert(!ids.has(r.sid));ids.add(r.sid);
    assert.equal(r.layout,hash(JSON.stringify(frames)));
    assert.equal(r.frames,frames.length);
    assert.deepEqual(r.bill,bill);
    assert.deepEqual(r.inputs,fixtureFor(p.overlap).map(hash));
    assert.deepEqual(r.verdict,{correct:true,authenticated:true,values:n,tags:n,shareBytes:544,toChecker:688});
    const phases=['setup','correlation','preprocess','online'];
    assert.deepEqual(Object.keys(r.counts),phases);
    assert.deepEqual(r.streams.map(x=>x.phase),phases);
    for(const s of r.streams){
      for(const d of [s.sent,s.received])assert.match(d,/^[0-9a-f]{64}$/);
      const rows=frames.filter(x=>x.phase===s.phase),payload=sum(rows,x=>x.len);
      const [A,B]=roles.map(role=>sum(rows.filter(f=>f.role===role),f=>16+f.tag.length+f.len));
      assert.deepEqual(r.counts[s.phase],{A,B,total:A+B,payload,headers:A+B-payload,frames:rows.length});
    }
    assert.equal(r.total,sum(Object.values(r.counts),x=>x.total));
    assert.equal(r.counts.correlation.payload,sum(Object.values(bill),x=>x));
    if(i%2){
      const old=data.runs[i-1];
      assert.deepEqual(old.inputs,r.inputs);
      for(const phase of ['setup','preprocess','online'])assert.deepEqual(old.counts[phase],r.counts[phase]);
    }
  }
}
module.exports={schedule,review,run};
if(require.main===module)(async()=>{
  const file=path.join(__dirname,'run07.json'),arg=process.argv[2];
  assert([undefined,'--record','--check'].includes(arg));
  const data=arg==='--check'?JSON.parse(fs.readFileSync(file,'utf8')):await run();
  review(data);
  if(arg==='--record')fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n',{flag:'wx'});
  console.table(data.runs.map(x=>({...x.plan,frames:x.frames,gen:x.counts.correlation.total,total:x.total})));
})().catch(e=>{console.error(e);process.exitCode=1;});
