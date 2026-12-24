'use strict';
const assert=require('node:assert/strict'),crypto=require('node:crypto');
const P=require('./frozen/plan38.cjs'), F=require('./frozen/source/base/lab/field02.cjs');
const {ro,vectorKey,finish,simulation}=require('./receiver43.cjs');
const c=P.config(),L=c.logical,N=65536,at=L.length-6;
assert.equal(at,83903);
const sid=Buffer.alloc(32,33),prefix=Buffer.alloc(32,41);
const A=Buffer.alloc(32,74),B=Buffer.alloc(32,98),z=Buffer.alloc(32);
function packet(i,b){return {header:P.head(c.transport[L[at+i].first]),body:b};}
const frames=[packet(0,ro(sid,L[at],'seed','A',[A])),packet(1,ro(sid,L[at+1],'seed','B',[B])),
 packet(2,A),packet(3,B)];
const ack=ro(sid,L[at+4],'confirm','P',[prefix,...frames.flatMap(p=>[p.header,p.body])]);
frames.push(packet(4,ack),packet(5,ack));
const key=vectorKey(sid,L,A,B);
assert.notEqual(vectorKey(sid,L,B,A),key);
function xor(x,y){assert.equal(x.length,y.length);let a=Buffer.alloc(x.length);for(let i=0;i<x.length;i++)a[i]=x[i]^y[i];return a;}
function pair(X,Y,k){const s=new Set(Y);return F.encode(X.flatMap(t=>s.has(t)?[t,F.mul(t,k)]:[0n,0n]));}
const fake=Array.from({length:N},(_,j)=>BigInt(j+2)),X=fake.map(x=>x*3n),Y=fake.map(x=>x*5n);
const block=b=>crypto.createHash('shake256',{outputLength:32*N}).update(b).digest();
const U=block('ideal-U'),raw=block('virtual honest');
const M=block('random');
const normal=finish(c,sid,prefix,frames,raw);
assert(normal.deliver&&normal.out.equals(xor(raw,block(Buffer.from(key,'hex')))));
for(const role of 'AB'){
  const seed=role==='A'?B:A,other=role==='A'?A:B,time=role==='A'?3:2;
  const program=()=>({corrupt:role,seed,queriesAtCommit:[z,other],pages:new Map(),M});
  for(let j=0;j<=6;j++){
    const prog=program(),p=finish(c,sid,prefix,frames.slice(0,j),raw,prog);
    assert.equal(p.deliver,j===6);assert.equal(p.visible,j);
    assert.equal(p.assignedAt,j>=time?time:null);
    if(j>=time)assert(prog.pages.get(key).equals(M));
  }
  for(let j=0;j<6;j++)for(const part of ['header','body']){
    const input=frames.map(p=>({header:Buffer.from(p.header),body:Buffer.from(p.body)}));
    input[j][part][0]^=1;
    const result=finish(c,sid,prefix,input,raw,program());
    assert(!result.deliver);
  }
  const conflict=program(),old=new Map([[N-1,z]]);
  conflict.pages.set(key,old);
  const fail=finish(c,sid,prefix,frames,raw,conflict);
  assert(!fail.deliver&&fail.visible===time&&conflict.pages.get(key)===old);
  const late=program();late.queriesAtCommit=[z];
  const refused=finish(c,sid,prefix,frames,raw,late);
  assert(!refused.deliver&&!late.pages.size);
  assert.equal(refused.visible,role==='B'?4:3);
  const [corrupt,dummyW,realW]=[58n,188n,575n];
  const d=role==='A'?X:Y;
  const tc=role==='A'?pair(X,fake,corrupt^dummyW):pair(fake,Y,corrupt^dummyW);
  const tv=pair(X,Y,corrupt^realW);
  let calls=0;
  const sim=simulation(c,sid,prefix,role,corrupt,d,dummyW,raw,v=>{
    assert.deepEqual(v,d);calls++;return U;});
  const pages=new Map(),s=sim(frames,seed,[other],pages);
  assert.equal(calls,1);assert(s.deliver);assert.equal(s.assignedAt,time);
  const ref=xor(raw,tc);assert(xor(pages.get(key),ref).equals(U));
  const honestRaw=xor(tv,ref);
  assert(xor(honestRaw,pages.get(key)).equals(xor(tv,U)));
  assert.throws(()=>sim(frames,seed,[other],pages));
  assert.equal(calls,1);
}
console.log('PASS both roles; 14 prefix lengths, 24 altered fields, 2 old-page and 2 late cases, both 65536-pair complements');
