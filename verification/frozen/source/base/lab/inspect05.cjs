'use strict';
// External only. Different field multiplication and wire-size derivation.
// Never import endpoint execution, gates, OT code or field02 arithmetic.
const {hash,seed}=require('../tools/score.cjs');
const {isDeepStrictEqual:equal}=require('node:util');
const ensure=(b,msg)=>{if(!b)throw Error(msg);};
const phases=['setup','correlation','preprocess','online'];
const roles=['A','B'];
const other=r=>r==='A'?'B':'A';
const empty=()=>({setup:0,correlation:0,preprocess:0,online:0});
const total=a=>phases.reduce((s,k)=>s+a[k],0);
function read(b,i) {
  let x=0n;
  for(let j=15;j>=0;j--)x=(x<<8n)|BigInt(b[16*i+j]);
  return x;
}
function times(x,y) {
  let z=0n;
  for(let i=127n;i>=0n;i--){
    z<<=1n;
    if(z>>128n)z^=(1n<<128n)|0x87n;
    if((x>>i)&1n)z^=y;
  }
  return z;
}
function verify(inputs,deliveries,n,overlap) {
  for(const r of roles){
    ensure(Buffer.isBuffer(inputs[r])&&inputs[r].length===16*n,'fixture');
    ensure(Buffer.isBuffer(deliveries[r])&&deliveries[r].length===16*(1+2*n),'delivery');
  }
  const {A,B}=deliveries;
  const keys=r=>Array.from({length:n},(_,i)=>read(inputs[r],i));
  const x=keys('A'),y=keys('B');
  for(const v of [x,y])ensure(new Set(v).size===n&&v.every(t=>t>1n&&t<2n**127n),'fixture keys');
  const set=new Set(y),omega=read(A,0)^read(B,0);
  let cnt=0,wrong=0,bad=0;
  for(let i=0;i<n;i++){
    const z=set.has(x[i])?x[i]:0n;
    if(z!==0n)cnt++;
    const u=read(A,1+2*i)^read(B,1+2*i);
    const tag=read(A,2+2*i)^read(B,2+2*i);
    if(u!==z)wrong++;
    if(times(omega,z)!==tag||times(omega,u)!==tag)bad++;
  }
  return {correct:wrong===0&&cnt===overlap,authenticated:bad===0};
}
// Only public frame labels and lengths. This is an independent count oracle,
// never a source of actual endpoint counters.
function manifest(n) {
  const rows=[];
  const frame=(phase,tag,role,len)=>rows.push({phase,tag,role,len,serial:rows.length,bytes:16+tag.length+len});
  const both=(phase,tag,len)=>roles.forEach(r=>frame(phase,tag,r,len));
  const bytes=k=>Math.ceil(k/8);
  both('setup','hello',64);both('setup','ready',32);
  for(const r of roles){
    const raw=(r==='A'?384*n*n+1466*n:256*n*n+1465*n);
    const prefix='rot/'+r+'/';
    frame('correlation',prefix+'pairs',r,8448);
    frame('correlation',prefix+'base',other(r),33);
    frame('correlation',prefix+'matrix',other(r),128*bytes(raw));
  }
  function batch(name,count,bits=false,sides=roles) {
    for(const r of sides){
      frame('preprocess',r+'/'+name+'/choice',other(r),bytes(count));
      frame('preprocess',r+'/'+name+'/adjust',r,bits?bytes(count):16*count);
    }
  }
  batch('mixed',128*n*n,false,['A']);
  batch('output',n,false,['A']);
  batch('pair',189*n,true);
  batch('triple',62*n,true);
  batch('oldFields',128*(2*n*n+4*n));
  batch('oldBits',445*n);
  batch('newFields',256*n);
  batch('newBits',n);
  both('preprocess','prepared',32);
  const seal=tag=>{
    both('online',tag+'/MAC.digest',32);both('online',tag+'/MAC.salt',32);
  };
  both('online','input',16*n);
  frame('online','ratio','A',16*n);frame('online','coeff','B',16*n);
  seal('inputCheck');
  frame('online','alpha','A',16);
  frame('online','Bob.response','B',16*(n+1));
  for(const [tag,width] of Object.entries({entry:128,gate1:43,gate2:14,gate3:5,gate4:2,gate5:1,last:1})){
    both('online',tag,bytes(width*n));seal(tag);
  }
  for(const tag of ['refresh.commit','refresh.open','deliver'])both('online',tag,32);
  return rows;
}
function audit(p,trial,session,inputs,metrics,seen,buildHash,sid,rows=manifest(p.n)) {
  const expected={A:empty(),B:empty()};
  if(seen!==null)ensure(equal(seen,rows),'observed wire schedule');
  for(const f of rows)expected[f.role][f.phase]+=f.bytes;
  for(const role of roles){
    const r=metrics[role];
    const want={role,system:p.candidate,trial,session,seed:seed(p,trial),mode:'local-loopback-test',
      sid,buildHash,datasetHash:hash(inputs[role]),correct:true,authenticated:true,check:'external-pass',
      realCorrelation:false,includesAllCosts:false,malicious:false,hiddenCardinality:false,
      frames:rows.length,sent:expected[role],received:expected[other(role)],
      written:total(expected[role]),read:total(expected[other(role)])};
    for(const k of ['n','overlap','keyBits','securityBits','threads','profile'])want[k]=p[k];
    for(const [k,v] of Object.entries(want))ensure(equal(r[k],v),'metric '+k);
    for(const k of ['onlineMs','totalMs','checkMs'])ensure(Number.isFinite(r[k])&&r[k]>0,'time');
    ensure(r.totalMs>=r.onlineMs,'time ordering');
    ensure(/^[0-9a-f]{64}$/.test(sid)&&/^[0-9a-f]{64}$/.test(buildHash),'hash');
    ensure(equal(Object.keys(r).sort(),[...Object.keys(want),'onlineMs','totalMs','checkMs'].sort()),'extra fields');
  }
  const {A,B}=metrics,stages=empty();
  for(const k of phases){
    ensure(A.sent[k]===B.received[k]&&B.sent[k]===A.received[k],'balance');
    stages[k]=A.sent[k]+B.sent[k];
  }
  return {frames:rows.length,stages,bytes:total(stages),totalMs:Math.max(A.totalMs,B.totalMs),
    onlineMs:Math.max(A.onlineMs,B.onlineMs),checkMs:Math.max(A.checkMs,B.checkMs)};
}
module.exports={verify,manifest,audit};
