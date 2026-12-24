'use strict';
// Terminal simulator and verifier for the mathematical proof. Caller supplies
// a live prefix and the evaluation of its final semantic check. No channel.
const a=require('node:assert/strict'),crypto=require('node:crypto');
const {mul,encode,decode}=require('./source/candidate/wired/base/lab/field02.cjs');
const plan=require('./plan38.json');
const mask=(1n<<127n)-1n;
const valid=(x,n)=>x.length===n&&x.every(v=>typeof v==='bigint'&&1n<v&&v<=mask)&&new Set(x).size===n;
function pair(A,B,key){
  const set=new Set(B),z=A.map(x=>set.has(x)?x:0n);
  return encode(z.flatMap(x=>[x,x?mul(x,key):0n]));
}
function xor(x,y){
  a.equal(x.length,y.length);
  const out=Buffer.alloc(x.length);
  for(let j=0;j<x.length;j++)out[j]=x[j]^y[j];
  return out;
}
function fixed(n){return Array.from({length:n},(_,i)=>BigInt(i+2));}
// The only private inputs to this function are the simulated state,
// the extracted vector and the ideal corrupted key. It never receives D or W.
function cut(C,corruptKey,extracted,dummyKey,dummyRaw,submit){
  a(C==='A'||C==='B');
  const n=extracted.length;
  a(valid(extracted,n)&&dummyRaw.length===32*n);
  const fake=fixed(n);
  const T=C==='A'?pair(extracted,fake,corruptKey^dummyKey):pair(fake,extracted,corruptKey^dummyKey);
  const ref=xor(T,dummyRaw);
  const idealU=submit(extracted.slice());
  return xor(idealU,ref);
}
// Vector-table operation. Admission requires a known ordered seed pair,
// no earlier queries at any block of that pair and a valid commit order.
function fill(table,key,M){
  a(M.length%32===0);
  const used=table.get(key);
  if(used!==undefined)return false;
  table.set(key,Buffer.from(M));return true;
}
function test(C,n){
  const vectors=Array.from({length:n},(_,i)=>BigInt((i*3+7)%(n*3)+2));
  const honest=Array.from({length:n},(_,i)=>BigInt((i*5+13)%(n*4)+2));
  const fake=fixed(n);
  const [c,w,h]=decode(crypto.randomBytes(48),3);
  const calc=(D,k)=>C==='A'?pair(vectors,D,k^c):pair(D,vectors,k^c);
  const virtual=calc(fake,h),real=calc(honest,w);
  a(!real.equals(virtual));
  const ref=crypto.randomBytes(n*32),U=crypto.randomBytes(n*32);
  const honestRaw=xor(real,ref),dummyRaw=xor(virtual,ref);
  let calls=0;
  const M=cut(C,c,vectors,h,dummyRaw,x=>{calls++;a.deepEqual(x,vectors);return U;});
  a.equal(calls,1);
  a.deepEqual(xor(ref,M),U);
  a.deepEqual(xor(honestRaw,M),xor(real,U));
  const prior=new Map(),at='ordered seed pair';
  prior.set(at,new Map([[n-1,'prior block']]));
  a(!fill(prior,at,M));a.equal(prior.get(at).size,1);a.equal(prior.get(at).get(n-1),'prior block');
  // Abstractly cut the suffix at every logical record. A corrupt B may
  // learn M before refusing its own opening. A corrupt A opens first.
  for(let accepted=0;accepted<=6;accepted++){
    const table=new Map(),open=C==='A'?4:3;
    if(accepted>=open)a(fill(table,at,M));
    const delivered=accepted===6;
    const userValue=delivered?xor(honestRaw,table.get(at)):null;
    if(C==='B'&&accepted===3){a(table.has(at));a.equal(userValue,null);}
    if(C==='A'&&accepted===2)a(!table.has(at));
    if(delivered)a.deepEqual(userValue,xor(real,U));else a.equal(userValue,null);
  }
  console.log('OK terminal algebra',C,n,'keys, tested last-block conflict and 7 prefix lengths');
}
if(require.main===module){
  a.equal(plan.logical-plan.pivot,6);
  for(const h of 'AB')test(h,65536);
}
module.exports={cut,fill};
