'use strict';
// Deliberately no dependency on the generator, its recipe, or the circuit.
const {isDeepStrictEqual:equal}=require('node:util');
const prior=require('./inspect05.cjs');
const roles=['A','B'],phases=['setup','correlation','preprocess','online'];
const peer=r=>r==='A'?'B':'A';
const bytes=n=>Math.ceil(n/8);
const check=(ok,why)=>{if(!ok)throw Error(why);};
function demand(n){
  const p=Math.ceil(189*n/32),t=Math.ceil(62*n/32),h=p+t;
  // Count by consumer, in bits of OT. Internal uses 2 batches and output 1.
  const cells=n*n+n;
  const fields=[
    [9*h+3+2*cells+n+1,7*h+3+cells+2*n+1],
    [9*n+2,7*n+2]
  ];
  const old=2*h,fresh=2*n;
  const cot=[['tree0','A',248*n]];
  for(const [g,id] of ['old','new'].entries()){
    const m=g?fresh:old;
    cot.push([id+'/alpha','A',128*m],[id+'/beta','B',256*m]);
    for(const [i,r] of roles.entries()){
      const prefix=id+'/'+r+'/';
      cot.push([prefix+'field',peer(r),128*fields[g][i]],
        [prefix+'bit',peer(r),g?n:194*n+128*h]);
      if(!g||!i)cot.push([prefix+'key127',peer(r),127*n]);
    }
  }
  const rot=744*(old+fresh);
  const extended={A:rot,B:0};
  for(const [,r,k] of cot)extended[r]+=k;
  return {p,t,old,fresh,cot,extended,rot,tree:248*n,
    vole:[old,2*old,fresh,2*fresh],fields};
}
function manifest(n){
  const rows=[],legacy=prior.manifest(n);
  let phase='setup';
  const one=(tag,role,len)=>rows.push({phase,tag,role,len,serial:rows.length,bytes:16+tag.length+len});
  const both=(tag,len)=>roles.forEach(r=>one(tag,r,len));
  const inherit=()=>legacy.filter(r=>r.phase===phase).forEach(r=>one(r.tag,r.role,r.len));
  inherit();
  const {p,t,old,fresh,cot,extended}=demand(n);
  phase='correlation';
  for(const r of roles){
    one('base/'+r+'/S',peer(r),4224);one('base/'+r+'/R',r,4224);
    const tag='ext/'+r+'/';
    for(let j=0;j<4;j++)one(tag+'U'+j,peer(r),32*(bytes(extended[r])+16));
    one(tag+'challenge',r,32);one(tag+'proof',peer(r),32);both(tag+'accepted',32);
  }
  for(const [label,r,count] of cot)one('cot/'+label,r,16*count);
  both('ports',32);
  phase='preprocess';
  function coin(tag){both(tag+'/commit',32);both(tag+'/open',32);}
  function seal(tag){both(tag+'/MAC.digest',32);both(tag+'/MAC.salt',32);}
  function proof(tag,r){one(tag+'/rho',peer(r),16);one(tag+'/proof',r,32);}
  function supply(id,m){
    one(id+'/rot/d','B',77*m);one(id+'/rot/e','A',154*m);
    one(id+'/blindB','B',16*m);coin(id+'/shiftA');
    one(id+'/blindA','A',32*m);coin(id+'/shiftB');
    one(id+'/a','A',32*m);one(id+'/s','A',32*m);
    one(id+'/t','B',32*m);one(id+'/b','B',16*m);
    coin(id+'/lambda');one(id+'/z','A',16*m);seal(id+'/aux');
  }
  function multiply(tag,h,decode){
    for(const r of roles){one(tag+'/local'+r,r,16*h);proof(tag+'/'+r,r);}
    one(tag+'/dx','A',32*h);one(tag+'/dy','B',32*h);
    seal(tag+'/diff');
    if(decode){both(tag+'/decode',16*h);seal(tag+'/decode');}
  }
  supply('old',old);
  multiply('old/pair',p,true);multiply('old/triple',t,true);
  one('new/copy/q','A',16*n);
  for(const r of roles)one('new/copy/bit'+r,r,bytes(n));
  for(const r of roles)one('new/copy/hide'+r,r,16);
  coin('new/copy/eta');
  for(const r of roles)one('new/copy/value'+r,r,16);
  seal('old/copy/old');seal('new/copy/new');
  supply('new',fresh);multiply('new/product',n,false);
  one('tree0/swap','B',15*n);one('tree0/path','A',n*(31*112+15*(n+2)));
  one('old/table/b','B',16*n);one('old/table/key','B',16);
  coin('old/table/project');one('table/seal','A',32);coin('old/table/shift');
  one('old/table/t0','B',16*n*(n+1));one('table/left','A',32+32*n*n);
  one('old/table/s','A',16*n*(n+1));one('old/table/inverse','A',16*n);
  coin('old/table/lambda');one('old/table/z','A',16*n);
  seal('old/table/raw');proof('old/table/power','A');
  both('prepared',32);
  phase='online';inherit();
  return rows;
}
function item({phase,tag}){
  if(phase==='setup'||phase==='online')return phase;
  if(phase==='correlation'){
    if(tag.startsWith('base/'))return 'baseOT';
    if(tag.startsWith('ext/'))return tag.includes('/U')?'extension':'consistency';
    if(tag==='ports')return 'portSync';
    if(tag==='cot/tree0')return 'treeCOT';
    if(/\/(alpha|beta)$/.test(tag))return 'longVOLE';
    return 'auth';
  }
  if(tag==='prepared')return 'preprocessSync';
  if(tag.startsWith('tree0/'))return 'tree';
  if(tag.includes('table/'))return 'table';
  if(tag.includes('/copy/'))return 'transfer';
  if(tag.includes('/rot/'))return 'twoRows';
  if(/^old\/(pair|triple)\//.test(tag))return 'packed';
  if(tag.startsWith('new/product/'))return 'product';
  return 'supply';
}
function breakdown(rows){
  const costs={};
  for(const row of rows){
    const k=item(row);
    const c=costs[k]??={phase:row.phase,A:0,B:0,frames:0,headers:0,payload:0};
    check(row.phase===c.phase,'phase overlap');
    c[row.role]+=row.bytes;c.frames++;c.headers+=row.bytes-row.len;c.payload+=row.len;
  }
  return costs;
}
function validateUsage(m){
  const {stages,total,startRSS,stopRSS,peakKiB}=m.usage;
  const uint=x=>Number.isSafeInteger(x)&&x>=0;
  const sum={ns:0,userUs:0,systemUs:0};
  check(equal(Object.keys(stages).sort(),[...phases].sort()),'stages');
  for(const phase of phases){
    const s=stages[phase];
    check(equal(Object.keys(s).sort(),Object.keys(sum).sort())&&s.ns>0,'phase cost');
    for(const k of Object.keys(sum)){
      check(uint(s[k]),'usage');
      sum[k]+=s[k];
    }
  }
  check(equal(sum,total)&&m.onlineMs===stages.online.ns/1e6&&m.totalMs===total.ns/1e6,'resource total');
  check([startRSS,stopRSS,peakKiB].every(x=>uint(x)&&x>0)&&
    peakKiB*1024>=Math.max(startRSS,stopRSS),'RSS');
  check(equal(m.usage,{stages,total,startRSS,stopRSS,peakKiB}),'usage fields');
  return {userMs:sum.userUs/1000,systemMs:sum.systemUs/1000,
    cpuMs:(sum.userUs+sum.systemUs)/1000,peakKiB};
}
function audit(plan,trial,session,inputs,metrics,seen,buildHash,sid){
  const rows=manifest(plan.n),plain={},cost={};
  for(const role of roles){
    const {usage,...other}=metrics[role];
    plain[role]=other;cost[role]=validateUsage(metrics[role]);
  }
  const summary=prior.audit(plan,trial,session,inputs,plain,seen,buildHash,sid,rows);
  // Counters at both sockets are primary. Reconstruct the disjoint breakdown
  // from observed frames when present, otherwise from the public schedule.
  const byItem=breakdown(seen??rows),items=Object.values(byItem);
  for(const phase of phases)for(const role of roles)
    check(items.filter(x=>x.phase===phase).reduce((a,x)=>a+x[role],0)===metrics[role].sent[phase],'subtotal');
  const headers=items.reduce((s,x)=>s+x.headers,0),payload=items.reduce((s,x)=>s+x.payload,0);
  check(summary.bytes===headers+payload&&summary.bytes===metrics.A.written+metrics.B.written,'cold total');
  return {...summary,cost,headers,payload,byItem,source:seen?'tap-and-sockets':'sockets-with-schedule'};
}
// Socket writes may complete before the relay sees them. After refusal or
// truncation the relay may never see the rest of that sender's burst.
function auditStopped(n,role,p,seen){
  const rows=manifest(n);
  check(roles.includes(role)&&phases.includes(p.phase)&&Number.isInteger(p.frames)&&
    p.frames>=0&&p.frames<=rows.length,'prefix length');
  check(equal(seen,rows.slice(0,seen.length))&&rows.slice(seen.length,p.frames)
    .every(f=>f.role===role),'unobserved receive');
  for(const [key,pending,total] of [['sent',p.pendingWrite,p.written],['received',p.pendingRead,p.read]]){
    check(Number.isSafeInteger(pending)&&pending>=0,'pending bytes');
    const count=Object.fromEntries(phases.map(k=>[k,0]));
    for(const row of rows.slice(0,p.frames))if((row.role===role)===(key==='sent'))count[row.phase]+=row.bytes;
    count[p.phase]+=pending;
    check(equal(p[key],count)&&Object.values(count).reduce((a,b)=>a+b,0)===total,'prefix bytes');
  }
}
module.exports={manifest,audit,demand,breakdown,auditStopped};
