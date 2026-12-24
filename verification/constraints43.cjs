'use strict';
// Evaluate a homogeneous relation at a verifier's key. All private entries
// below are *verification columns*, already updated by the received offsets.
// No claimed true/false flag or target supplied by the other role.
const assert=require('node:assert/strict');
const {mul,pow,Q}=require('./frozen/source/base/lab/field02.cjs');
const n=65536,N=66048,D=229;
const valid=x=>typeof x==='bigint'&&x>=0n&&x<Q;
function checked(x){assert(valid(x));return x;}
function array(v,m){assert(Array.isArray(v)&&v.length===m);return v;}
function at(v,i){return checked(v[i]);}
function target(L,r,w){
  const k=checked(w.key),rho=checked(w.rho),d=r.bytes/16;
  const mask=array(w.masks,d-1);let acc=0n,num=0;
  function push(x){acc=mul(acc,rho)^x;num++;}
  function finish(){
    assert(num>0);
    let z=0n;
    for(let j=mask.length-1;j>=0;j--)z=mul(z,k)^at(mask,j);
    return acc^z;
  }
  if(d===2){
    let m;
    if(r.tag==='powers.response')m=(Number(r.scope.slice(4))<512?65:64)*D;
    else{
      assert(['indices.response','mul.response'].includes(r.tag));
      const src=L[r.slot-2];assert(src.tag===(r.tag==='indices.response'?'indices':'mullocal'));
      m=src.bytes/16;
    }
    const a=array(w.x,m),b=array(w.y,m),z=array(w.z,m);
    for(let j=0;j<m;j++)push(mul(at(a,j),at(b,j))^mul(k,at(z,j)));
    return finish();
  }
  assert.equal(d,34);
  const s=Array.from({length:35},(_,i)=>pow(k,i));
  const a=checked(w.point),xi=checked(w.xi);
  const pub=x=>mul(k,x);
  const factor=(i,x)=>pub(a^mul(xi,BigInt(i)))^x;
  function chain(m,ends,entry){
    array(ends,Math.ceil(m/32));let u=k;
    for(let i=0;i<ends.length;i++){
      for(let j=0;j<32;j++){
        const v=32*i+j;
        u=mul(u,v<m?entry(v):k);
      }
      const next=at(ends,i);
      push(mul(k,u^mul(s[32],next)));u=next;
    }
    return u;
  }
  if(r.tag==='Return.response'){
    const sig=array(w.sigma,N),flag=array(w.flag,N),bits=array(w.bits,N);
    const l=chain(N,w.left,i=>pub(a) ^ mul(xi,at(sig,i)) ^ pub(at(flag,i)));
    const z=chain(N,w.right,i=>factor(i,at(bits,i)));
    push(mul(s[33],l^z));return finish();
  }
  const alice=r.tag==='Alice.response';
  assert(alice||r.tag==='Bob.response');
  const m=alice?N:n;
  const t=checked(w.t);assert(t>>127n===1n);
  const values=array(w.values,m),weight=array(w.weights,m),hash=array(w.hash,m);
  const lo=array(w.lo,m),hi=array(w.hi,m),q=array(w.quotient,2);
  const den=array(w.den,m/32),sum=array(w.sum,m/32),weighted=array(w.weighted,m/32);
  let A=k,B=0n,C=0n;
  for(let i=0;i<m/32;i++){
    C=mul(C,k);
    for(let j=0;j<32;j++){
      const l=i*32+j;
      const h=pub(t)^at(values,l),p=mul(A,at(weight,l));
      C=mul(C,h)^mul(p,at(hash,l));B=mul(B,h)^p;A=mul(A,h);
    }
    push(mul(k,A^mul(s[32],at(den,i))));
    push(mul(k,B^mul(s[32],at(sum,i))));
    push(C^mul(s[33],at(weighted,i)));
    A=den[i];B=sum[i];C=weighted[i];
  }
  const pad=pow(t^1n,m-n),g=mul(t,t^1n);
  let poly=0n;array(w.L,n);
  for(let j=n-1;j>=0;j--)poly=mul(poly,t)^at(w.L,j);
  const H=1n^mul(g,poly);
  push(mul(s[33],B^pub(pad)));
  push(mul(s[32],mul(g,mul(C,k))^mul(mul(H,pad),s[2])^
       mul(mul(t^1n,at(q,0))^mul(t,at(q,1)),A)));
  if(alice){
    array(w.sigma,N);array(w.inputs,n);array(w.tau,N);
    const lhs=chain(N,w.left,i=>pub(a)^mul(xi,at(w.sigma,i))^at(values,i));
    const rhs=chain(N,w.right,i=>{
      const j=w.tau[i];assert(Number.isInteger(j)&&j>=0&&j<N);
      return factor(i,j>=n?k:at(w.inputs,j));
    });
    push(mul(s[33],lhs^rhs));
    for(let i=0;i<N;i++){
      const id=i<512*65?Math.floor(i/65):512+Math.floor((i-512*65)/64);
      const b=pub(BigInt(id));
      push(mul(s[31],mul(values[i]^k,mul(at(lo,i)^b,at(hi,i)^b))));
    }
  }else{
    array(w.coeff,1024*D);
    const lhs=chain(1024,w.left,i=>{
      const t=a^mul(xi,BigInt(i));let z=0n;
      for(let j=D-1;j>=0;j--)z=mul(z,t)^at(w.coeff,i*D+j);
      return k^mul(t,z);
    });
    const rhs=chain(2*n,w.right,i=>{
      const j=i>>1;return pub(a)^at(values,j)^mul(xi,at((i&1)?hi:lo,j));
    });
    push(mul(s[31],mul(s[2],lhs)^mul(mul(q[0],q[0]),rhs)));
  }
  return finish();
}
module.exports={target};
