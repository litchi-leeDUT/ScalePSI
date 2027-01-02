'use strict';
// External verifier, only for synthetic data. No file or network transport.
// Accept transferred, mutable buffers. Never return shares, keys or match bits.
const fs=require('node:fs'),path=require('node:path');
const {ensure,hash}=require('../tools/score.cjs');
const roles=['A','B'];
const code={baseline:1,candidate:2};
function verifierHash(){
  const sources=['verifier08.cjs','output07.cjs','inspect05.cjs','versions07.json','../tools/score.cjs'];
  return hash(JSON.stringify(sources.map(x=>[x,hash(fs.readFileSync(path.join(__dirname,x)))])));
}
function size(kind,n){
  ensure(Object.hasOwn(code,kind)&&Number.isSafeInteger(n)&&n>=1&&n<=65536,'vector shape');
  return kind==='baseline'?40+96*n:16+32*n;
}
// The 72-byte prefix is an application binding, not a transport authenticator.
function prefix({kind,context,sid},role){
  ensure(roles.includes(role)&&Object.hasOwn(code,kind)&&
    [context,sid].every(x=>typeof x==='string'&&/^[0-9a-f]{64}$/.test(x))&&sid!==context,'session');
  return Buffer.concat([Buffer.from('SP08'+role),Buffer.of(code[kind],0,0),
    Buffer.from(context,'hex'),Buffer.from(sid,'hex')]);
}
function envelope(job,role,delivery){
  ensure(Buffer.isBuffer(delivery)&&delivery.length===size(job.kind,job.n),'delivery length');
  const h=prefix(job,role),out=Buffer.alloc(h.length+delivery.length);
  h.copy(out);delivery.copy(out,h.length);
  return out;
}
function verify(job,inputs,frames){
  const {kind,n,overlap}=job,deliveries={};
  const {inspect}=require('./output07.cjs');
  const start=process.hrtime.bigint();
  try{
    ensure(Number.isSafeInteger(overlap)&&overlap>=0&&overlap<=n,'overlap');
    for(const role of roles){
      const b=frames[role],h=prefix(job,role);
      ensure(Buffer.isBuffer(b)&&b.length===h.length+size(kind,n)&&
        b.subarray(0,h.length).equals(h),'delivery binding');
      deliveries[role]=b.subarray(h.length);
    }
    const verdict=inspect(kind,inputs,deliveries,n,overlap);
    return {...verdict,values:n,tags:(kind==='baseline'?2:1)*n,shareBytes:2*size(kind,n),
      toChecker:frames.A.length+frames.B.length,ns:Number(process.hrtime.bigint()-start)};
  }finally{
    for(const role of roles)if(Buffer.isBuffer(frames[role]))frames[role].fill(0);
  }
}
module.exports={envelope,verify,verifierHash};
