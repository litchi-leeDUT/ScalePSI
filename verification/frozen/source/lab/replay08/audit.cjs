'use strict';
const assert=require('node:assert/strict');
const {phases}=require('../../base/lab/config05.cjs');
const {manifest,demand}=require('../../base/lab/inspect06.cjs');
const {schedule}=require('../run07.cjs');
const {plan}=require('../offline06.cjs');
const {layout}=require('../barrier07.cjs');
const {plans,inputs,context,sha}=require('./run.cjs');
const {dictionary}=require('./wire.cjs');
const roles=['A','B'],sum=(xs,f)=>xs.reduce((s,x)=>s+f(x),0);
const hash=x=>assert.match(x,/^[a-f0-9]{64}$/);
const cost=short=>x=>(short&&x.phase==='correlation'?12:16+x.tag.length)+x.len;
const changes=xs=>xs.filter((r,i)=>i&&r!==xs[i-1]).length;
const stops={
  'v2/9/w0/j7/open':['joint opening','joint opening'],
  hello:['peer closed','context'],'ext/A/proof':['OT consistency','peer closed'],
  'j7/open':['joint opening','joint opening'],'g0/left':['left commitment','left commitment'],
  'refresh.open':['peer closed','refresh']
};
function expected(p){
  if(['kept','wide','slab10','slab13'].includes(p.mode))return require('../plan09.cjs').small(p,expected({...p,mode:'batch1'}));
  if(p.mode==='short')return expected({...p,mode:'batch1'});
  if(p.capacity)return require('./schedule.cjs').tablePlan(p);
  if(p.mode==='dense'){
    const {extended,rot}=demand(8);
    const main=4096*(3*8*9+16+2);
    const other=32*(extended.A+extended.B)-16*rot-main;
    return {frames:manifest(8).map(({phase,tag,role,len})=>({phase,tag,role,len})),
      bill:{main,other,extra:0,calls:21248,sync:64}};
  }
  const rg=p.mode==='batch1'?1:2;
  return {...schedule({rg,version:7}),blocks:layout(plan(8).items,rg)};
}
// Reconstruct extension metadata from transmitted lengths and inverse roles.
// All current jobs have a whole number of bytes of useful coordinates.
function account(frames,short=false){
  const bytes=cost(short);
  const ext=[];
  const tally={};
  for(const phase of [...new Set(frames.map(x=>x.phase))]){
    const group=frames.filter(x=>x.phase===phase);
    const [A,B]=roles.map(r=>sum(group.filter(f=>f.role===r),bytes));
    const payload=sum(group,x=>x.len);
    tally[phase]={A,B,payload,headers:A+B-payload,switches:changes(group.map(x=>x.role)),frames:group.length};
  }
  for(const [i,x] of frames.entries())if(x.phase==='correlation'&&x.tag.endsWith('/U0')){
    const g=frames.slice(i-2,i+8),sender=g[1].role;
    const coords=x.len/4-128;
    assert(Number.isInteger(coords)&&coords>0&&coords<=900000);
    const complete=g.length===10;
    assert(g.length>=8);
    for(const [j,r] of g.entries()){
      assert.equal(r.role,[x.role,sender,x.role,x.role,x.role,x.role,sender,x.role,'A','B'][j]);
      assert.equal(r.tag.split('/').at(-1),['S','R','U0','U1','U2','U3','challenge','proof','accepted','accepted'][j]);
      assert.equal(r.len,j<2?4224:j<6?x.len:32);
    }
    assert(sender!==x.role);
    const check=sum(g.slice(6),r=>r.len);
    assert.equal(sum(g,r=>r.len),16*coords+8448+2048+check);
    ext.push({first:i-2,sender,coords,base:8448,tail:128,tailBytes:2048,check,complete});
  }
  return {tally,ext,extensionSwitches:changes(ext.map(x=>x.sender)),wireSwitches:changes(frames.map(x=>x.role))};
}
function stage(blocks,r,fault){
  if(!blocks||fault==='hello')return null;
  const planned=sum(blocks,b=>16*b.n+(b.H===r?b.kind==='field'?16*b.n:Math.ceil(b.n/8):0));
  return {cap:8388608,planned,peak:planned,live:0,stored:blocks.length,
    replayed:fault==='j7/open'?0:blocks.length,wiped:planned};
}
function review(data,group){
  assert.equal(data.group,group);
  assert.match(data.batch,/^[a-f0-9-]{36}$/);
  assert.deepEqual(data.runs.map(r=>r.plan),plans(group));
  const seen=new Set(),used=new Set(),nonces=new Set(),report=[];
  for(const r of data.runs){
    const p=r.plan,fault=p.fault?.tag,{frames,bill,blocks,ws}=expected(p);
    const n=fault?frames.findIndex(x=>x.tag===fault&&x.role===p.fault.role)+1:frames.length;
    assert(n>0);
    const f=frames.slice(0,n),a=data.layouts[r.layout];
    assert.deepEqual(a,f);
    const short=p.mode==='short'||!!ws;
    assert.equal(r.layout,(short?'short/':'')+sha(JSON.stringify(a)));used.add(r.layout);
    const details=account(a,short),{tally,ext,wireSwitches,extensionSwitches}=details;
    assert.deepEqual(data.accounting[r.layout],details);
    assert.equal(sum(f,cost(short)),r.sent);
    const [A,B]=r.sides;
    assert(A.threadId!==B.threadId&&r.sides.length===2);
    if(group==='neutral'||r.nonce!==undefined){
      assert(typeof r.nonce==='string'&&!nonces.has(r.nonce));
      nonces.add(r.nonce);
    }
    // Only read the original synthetic fixtures with public overlap here.
    const base=r.nonce===undefined?sha(JSON.stringify(['replay08',data.batch,p])):context(data.batch,p,r.nonce);
    const ctx=short?dictionary(frames.filter(x=>x.phase==='correlation')).context(base):base;
    const fixtures=p.capacity?null:inputs(p);
    assert.equal(A.transcript,B.transcript);hash(A.transcript);
    assert.equal(A.sid,B.sid);
    if(fault==='hello')assert.equal(A.sid,null);
    else{hash(A.sid);assert(!seen.has(A.sid));seen.add(A.sid);}
    for(const [i,s] of r.sides.entries()){
      const role=roles[i],peer=roles[1-i];
      assert.equal(s.role,role);
      assert(Number.isSafeInteger(s.threadId)&&s.threadId>0);
      assert.equal(s.inputHash,fixtures?sha(fixtures[role]):null);
      assert.equal(s.context,ctx);
      assert.equal(s.stop,fault?stops[fault][i]:null);
      assert.deepEqual(s.stage,ws?require('../plan09.cjs').stats(ws,role,fault?0:-1):stage(blocks,role,fault));
      assert.deepEqual(s.steps.map(x=>x.phase),Object.keys(tally));
      for(const [j,z] of s.steps.entries()){
        const other=r.sides[1-i].steps[j],m=tally[z.phase];
        assert.equal(z.phase,phases[j]);
        assert.deepEqual([z.sent,z.received],[m[role],m[peer]]);
        assert.equal(z.tx,other.rx);hash(z.tx);
        if(!z.sent)assert.equal(z.tx,sha(''));
        assert.equal(z.samples,m.frames+2);
        for(const x of [z.userUs,z.systemUs])assert(Number.isSafeInteger(x)&&x>=0);
        for(const x of [z.elapsedNs,z.high.heapUsed,z.high.external,z.high.sharedRss,z.high.arrayBuffers])
          assert(Number.isSafeInteger(x)&&x>0);
      }
    }
    if(fault)assert.equal(r.verdict,null);
    else{
      assert.deepEqual(r.verdict,p.capacity?require('./table.cjs').verdict(p.capacity):
        {correct:true,authenticated:true,values:8,tags:8,shareBytes:544,toChecker:688});
      assert.equal(tally.correlation.payload,sum(Object.values(bill),x=>x));
      assert.equal(ext.length*10624,bill.calls);
      assert(ext.every(x=>x.complete));
    }
    report.push({mode:p.mode,case:fault||p.capacity||p.pair,sent:r.sent,
      frames:n,wireSwitches,extensions:ext.length,extensionSwitches,
      slowMs:Math.max(...r.sides.map(x=>sum(x.steps,t=>t.elapsedNs)))/1e6});
  }
  assert.deepEqual(Object.keys(data.layouts).sort(),[...used].sort());
  assert.deepEqual(Object.keys(data.accounting).sort(),[...used].sort());
  return report;
}
module.exports={review,account,expected};
