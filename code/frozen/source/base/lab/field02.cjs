'use strict';
// Independent polynomial-basis arithmetic and canonical encodings. Synthetic data only.
const assert = require('node:assert/strict');
const vec = (n, f) => Array.from({length:n}, (_,i)=>f(i));
const Q = 1n << 128n, top = Q >> 1n, modulus = Q | 135n;
const low = Q - 1n;
const bit = (x,i) => (x >> BigInt(i)) & 1n;
function mul(a,b) {
  if (!a || !b) return 0n;
  if (a===1n || b===1n) return a*b;
  if (a<b) [a,b]=[b,a];
  const u=a<<1n, v=a<<2n, w=a<<3n;
  const table=[0n,a,u,u^a,v,v^a,v^u,v^u^a,w,w^a,w^u,w^u^a,w^v,w^v^a,w^v^u,w^v^u^a];
  let z=0n;
  for (let j=0n; b; j+=4n,b>>=4n) z ^= table[Number(b&15n)]<<j;
  for (let h=z>>128n; h; h=z>>128n)
    z=(z&low)^h^(h<<1n)^(h<<2n)^(h<<7n);
  return z;
}
function pow(a,b) {
  let z=1n;
  for (let e=BigInt(b); e; e>>=1n,a=mul(a,a)) if(e&1n) z=mul(z,a);
  return z;
}
function inv(a) {
  assert(a!==0n,'zero divisor');
  return pow(a,Q-2n);
}
function inverses(xs) {
  let acc=1n;
  const out=xs.map(x=>{const prev=acc;acc=mul(acc,x);return prev;});
  acc=inv(acc);
  for(let j=xs.length-1;j>=0;j--) {out[j]=mul(acc,out[j]);acc=mul(acc,xs[j]);}
  assert.equal(acc,1n);
  return out;
}
// Coefficients in ascending order. A zero polynomial can have trailing zeroes.
const product=xs=>xs.reduce(mul,1n);
const sum=xs=>xs.reduce((x,y)=>x^y,0n);
const at=(f,t)=>f.reduceRight((r,c)=>mul(r,t)^c,0n);
const plus=(p,r)=>vec(Math.max(p.length,r.length),i=>(p[i]??0n)^(r[i]??0n));
function times(p,r) {
  const z=Array(p.length+r.length-1).fill(0n);
  for(let i=0;i<p.length;i++) if(p[i])
    for(let j=0;j<r.length;j++) z[i+j]^=mul(p[i],r[j]);
  return z;
}
const roots=xs=>xs.reduce((p,x)=>times(p,[x,1n]),[1n]);
function equalPoly(p,r,label) {assert(plus(p,r).every(x=>x===0n),label);}
function encode(xs) {
  const out=Buffer.alloc(16*xs.length);
  xs.forEach((x,i)=>{
    assert(x>=0n && x<Q);
    out.writeBigUInt64LE(BigInt.asUintN(64,x),16*i);
    out.writeBigUInt64LE(x>>64n,16*i+8);
  });
  return out;
}
function decode(buf,n,kind='field') {
  assert(buf instanceof Uint8Array,'byte array');
  if(!Buffer.isBuffer(buf)) buf=Buffer.from(buf);
  assert.equal(buf.length,n*16,'field length');
  return vec(n,i=>{
    const x=buf.readBigUInt64LE(16*i) | (buf.readBigUInt64LE(16*i+8)<<64n);
    if(kind==='offset') assert(x<top,'127-bit offset');
    if(kind==='point') assert(x>=top,'test point');
    if(kind==='ratio') assert(x,'zero ratio');
    return x;
  });
}
function permutation(p,n) {
  assert.equal(p.length,n,'permutation length');
  assert(p.every(x=>Number.isInteger(x) && x>=0 && x<n),'permutation range');
  assert.equal(new Set(p).size,n,'permutation duplicates');
  return p;
}
function readTau(buf,N,bits) {
  assert.equal(buf.length*8,N*bits,'tau length');
  let pos=0;
  return permutation(vec(N,()=>{
    let x=0;
    for(let t=0;t<bits;t++,pos++) x|=((buf[pos>>3]>>(pos&7))&1)<<t;
    return x;
  }),N);
}
function packTau(p,bits) {
  assert.equal(p.length*bits%8,0);
  const out=Buffer.alloc(p.length*bits/8);
  let i=0;
  for(const x of p) for(let j=0;j<bits;j++,i++) out[i>>3]|=((x>>j)&1)<<(i&7);
  return out;
}
// Local deterministic test fixture. Never used as a source of protocol secrets.
function stream(seed) {
  let s=BigInt(seed);
  return ()=>{s=(s*0x2360ed051fc65da44385df649fccf645n+0x5851f42d4c957f2dn)&low;return s^(s>>57n);};
}
module.exports={vec,Q,top,modulus,bit,mul,pow,inv,inverses,product,sum,at,plus,times,roots,
  equalPoly,encode,decode,permutation,readTau,packTau,stream};
