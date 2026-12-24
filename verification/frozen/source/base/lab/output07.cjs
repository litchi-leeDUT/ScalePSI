'use strict';
// Separate test process only. No private material in verdicts or exceptions.
const {ensure}=require('../tools/score.cjs');
const {verify}=require('./inspect05.cjs');
const P=BigInt(require('./versions07.json').baseline.prime);
const Q=1n<<127n;

function le(buf,offset,width){
  let x=0n;
  for(let i=offset+width-8;i>=offset;i-=8)x=(x<<64n)|buf.readBigUInt64LE(i);
  return x;
}
function keys(data,n){
  ensure(Number.isSafeInteger(n)&&n>0&&n<=65536&&Buffer.isBuffer(data)&&data.length===16*n,'key bytes');
  const list=Array.from({length:n},(_,i)=>le(data,16*i,16));
  ensure(list.every(x=>x>1n&&x<Q)&&new Set(list).size===n,'invalid keys');
  return list;
}
function field(buf,offset){
  const x=le(buf,offset,32);
  ensure(x<P,'noncanonical FourQ scalar');
  return x;
}
function expected(inputs,n,overlap){
  const x=keys(inputs.A,n),y=new Set(keys(inputs.B,n));
  const z=x.map(k=>y.has(k)?k:0n);
  ensure(z.filter(Boolean).length===overlap,'overlap');
  return z;
}
function inspect(kind,inputs,delivery,n,overlap){
  ensure(['baseline','candidate'].includes(kind),'system');
  ensure(delivery&&Object.keys(delivery).sort().join(',')==='A,B','two deliveries');
  if(kind==='candidate')return verify(inputs,delivery,n,overlap);
  const z=expected(inputs,n,overlap);
  const {A,B}=delivery;
  for(const b of [A,B])ensure(Buffer.isBuffer(b)&&b.length===40+96*n,'BeDOZa length');
  const ka=field(A,8),kb=field(B,8);
  let correct=[A,B].every(b=>b.readBigUInt64LE(0)===BigInt(overlap)),authenticated=true;
  for(let i=0;i<n;i++){
    const offset=40+96*i;
    const a=field(A,offset), b=field(B,offset);
    const padA=field(A,offset+32),padB=field(B,offset+32);
    const tagA=field(A,offset+64),tagB=field(B,offset+64);
    if((a+b)%P!==z[i])correct=false;
    if((padA+tagB)%P!==kb*a%P||(padB+tagA)%P!==ka*b%P)authenticated=false;
  }
  return {correct,authenticated};
}
module.exports={keys,expected,inspect,P};
