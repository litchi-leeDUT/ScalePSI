'use strict';
// Reference equations, without network, OT, random oracles or measurements.
// All functions operate on synthetic data. No imports from either snapshot.
const assert=require('node:assert/strict');
const {vec,top,bit,mul,inv,inverses,product,sum,at,plus,times,roots,equalPoly,
  encode,decode,permutation,readTau,packTau,stream}=require('./field02.cjs');
const indices=n=>vec(n,i=>i);
const G=x=>mul(x,x^1n);
const hash=(L,x)=>at(L,x)^inv(G(x));
function candidates(h,K) {
  const b=Math.log2(K/2);
  assert(Number.isInteger(b) && b>0 && 2*b<128);
  return [Number(h&BigInt(K/2-1)), K/2+Number((h>>BigInt(b))&BigInt(K/2-1))];
}
// Rows giving the three linear combinations of the 128 bit-line tags.
// The right-half constant belongs only in the public offset.
function project(tags,b) {
  assert.equal(tags.length,128);
  const row=xs=>sum(xs.map((m,j)=>mul(m,1n<<BigInt(j))));
  return [row(tags),row(tags.slice(0,b)),row(tags.slice(b,2*b))];
}
function lift(triple,rest,b) {
  const m=rest.slice();
  m[0]=m[b]=m[2*b]=0n;
  const [h,l,r]=project(m,b);
  m[0]=l^triple[1];m[b]=r^triple[2];
  m[2*b]=mul(h^triple[0]^m[0]^mul(m[b],1n<<BigInt(b)),inv(1n<<BigInt(2*b)));
  return m;
}
function checkProjection(r,d,tags,k,K) {
  const b=Math.log2(K/2);
  const values=x=>[x,...candidates(x,K).map(BigInt)];
  const raw=values(r);raw[2]^=BigInt(K/2);
  const v=values(r^d),off=values(d),m=project(tags,b);
  const ver=project(tags.map((u,i)=>u^mul(bit(r,i),k)),b);
  for(let j=0;j<3;j++) {
    assert.equal(raw[j]^off[j],v[j]);
    assert.equal(ver[j]^mul(k,off[j]),m[j]^mul(k,v[j]));
  }
  return v;
}
const quotient=xs=>[inv(product(xs)),inv(product(xs.map(x=>x^1n)))];
function declarations(z,L) {
  const real=z.filter(x=>x!==1n);
  const w=inverses(real.map((x,i)=>product(real.map((y,j)=>i===j?1n:x^y))));
  let j=0;
  return {z,w:z.map(x=>x===1n?0n:w[j++]),h:z.map(x=>x===1n?0n:hash(L,x)),q:quotient(real)};
}
// The formal coefficient test here is deliberately stronger than a random point.
// It never divides by a slot difference or assumes a claimed key is legal.
function checkHash({z,w,h,q},pads,L) {
  assert.equal(z.length,L.length+pads);
  assert.equal(q.length,2);
  assert.equal(w.length,z.length);assert.equal(h.length,z.length);
  let A=[1n], U=[0n], V=[0n];
  for(let j=0;j<z.length;j++) {
    const term=[z[j],1n];
    U=plus(times(U,term),times(A,[w[j]]));
    V=plus(times(V,term),times(A,[mul(w[j],h[j])]));
    A=times(A,term);
  }
  const C=roots(Array(pads).fill(1n)), g=[0n,1n,1n], H=plus([1n],times(g,L));
  equalPoly(U,C,'U=C');
  equalPoly(plus(times(g,V),times(H,C)),times([q[0],q[0]^q[1]],A),'GV+HC=QA');
  // Consequences tested only after the two identities.
  assert.equal(z.filter(x=>x===1n).length,pads,'padding count');
  const real=z.filter(x=>x!==1n);
  assert.equal(new Set(real).size,real.length);
  assert(!real.includes(0n));
  for(let i=0;i<z.length;i++) if(z[i]!==1n)
    assert.equal(mul(G(z[i]),h[i]),at(H,z[i]));
  const [q0,q1]=quotient(real);
  assert.equal(q[0],q0);
  assert.equal(q[1],q1^sum(z.map((x,i)=>x===1n?mul(w[i],h[i]):0n)));
  return {A,U,V,H,C};
}
function makeP(y,hy,K,D) {
  const P=vec(K,()=>[1n]);
  const rec=inverses(y);
  for(let j=0;j<y.length;j++) for(const g of candidates(hy[j],K)) {
    assert(P[g].length<=D,'Bob overflow');
    P[g]=times(P[g],[1n,rec[j]]);
  }
  return P.map(p=>p.concat(Array(D+1-p.length).fill(0n)));
}
// Independent check by factoring out each prescribed monic root. It also
// checks the residual scalars, including the empty buckets and Q_Y(0)^2.
function checkBuckets(P,B,D) {
  let scale=1n;
  const pending=P.map(p=>{
    assert.equal(p.length,D+1,'degree bound');
    assert.equal(p[0],1n,'normalization');
    const f=p.slice();while(f.at(-1)===0n) f.pop();return f;
  });
  B.z.forEach((y,j)=>{
    for(const g of candidates(B.h[j],P.length)) {
      const f=pending[g];
      assert(f.length>1,'missing root');
      for(let t=f.length-2;t>=0;t--) f[t]^=mul(y,f[t+1]);
      assert.equal(f.shift(),0n,'bucket root');
    }
  });
  for(const f of pending) {assert.equal(f.length,1,'extra degree');scale=mul(scale,f[0]);}
  assert(scale);assert.equal(scale,mul(B.q[0],B.q[0]),'quotient normalization');
  return scale;
}
// Total service extension, solely to witness the quantifier of fromTable.
// Match common keys to their Y index, and pair the two set differences by order.
// This choice never replaces a physical route and is never sent.
function serviceLabels(x,y,K,D) {
  const n=x.length;
  assert.equal(n,y.length);assert.equal(n%K,0);
  assert(2*n/K<=D);
  for(const keys of [x,y]) {
    assert.equal(new Set(keys).size,n);
    assert(keys.every(x=>x>1n && x<top));
  }
  const half=K/2,rank=new Map(y.map((v,j)=>[v,j])),X=new Set(x);
  const free=indices(n).filter(j=>!X.has(y[j]));
  let k=0;
  const match=x.map(v=>rank.get(v)??free[k++]);
  permutation(match,n);
  x.forEach((v,i)=>rank.set(v,match[i]));
  const labels=v=>{
    const g=(rank.get(v)??0)%half;
    return [g,g+half];
  };
  const route=match.map(j=>j%K);
  return {labels,route};
}
function switches(n,N,next) {
  const depth=2*Math.log2(n*2)-1;
  return vec(depth,l=>{
    const step=2**Math.min(l,depth-1-l);
    return vec(n,j=>{
      const i=j+Math.floor(j/step)*step;
      return [i,i+step,i+step<N?bit(next(),73):0n];
    });
  });
}
function traverse(sw,x,reverse=false) {
  const z=x.slice();
  for(const layer of reverse?sw.slice().reverse():sw) {
    for(const [i,j,c] of layer) {
      assert(c===0n || c===1n,'control');
      const delta=mul(c,z[i]^z[j]);
      z[i]^=delta;z[j]^=delta;
    }
  }
  return z;
}
function sigma(sw,N) {
  const L=sw[0].length*2;
  return permutation(traverse(sw,indices(L).map(BigInt),true).slice(0,N).map(Number),N);
}
function layout(n,K,extra) {
  assert.equal(n%K,0);
  return indices(K).flatMap(g=>Array(n/K+Math.floor(extra/K)+(g<extra%K?1:0)).fill(g));
}
// Augment along occupied slots. The checker below never receives this private pi.
function place(h,K,buckets) {
  const owner=Array(buckets.length).fill(-1);
  const slots=vec(K,g=>indices(buckets.length).filter(i=>buckets[i]===g));
  for(let i=0;i<h.length;i++) {
    const seen=new Set();
    function augment(j) {
      for(const g of candidates(h[j],K)) if(!seen.has(g)) {
        seen.add(g);
        for(const t of slots[g]) if(owner[t]<0 || augment(owner[t])) {owner[t]=j;return true;}
      }
      return false;
    }
    assert(augment(i),'Alice overflow');
  }
  let k=h.length;
  return owner.map(j=>j<0?k++:j);
}
function fixture(n,overlap,seed=17,K=8,extra=32,D=32) {
  const next=stream(seed),N=n+extra;
  const corpus=vec(2*n,()=>next()&(top-1n));
  const x=corpus.slice(0,n).reverse(),y=corpus.slice(n-overlap,2*n-overlap);
  const pad=x.map(()=>next()&(top-1n)),padB=y.map(()=>next()&(top-1n));
  const dx=encode(x.map((v,i)=>v^pad[i])),dy=encode(y.map((v,i)=>v^padB[i]));
  const L=vec(n,next),B=declarations(y,L),bucket=layout(n,K,extra);
  const pi=place(x.map(t=>hash(L,t)),K,bucket);
  const sw=switches(n,N,next);
  const forward=traverse(sw,pi.map(BigInt).concat(Array(2*n-N).fill(0n)));
  const tau=packTau(forward.slice(0,N).map(Number),Math.log2(n)+1);
  const z=pi.map(j=>x[j]??1n),A=declarations(z,L);
  const r=vec(N,next),rinv=inverses(r);
  const ratio=encode(z.map((v,i)=>mul(v,rinv[i])));
  const mask=vec(K,()=>vec(D,next));
  const e=makeP(y,B.h,K,D).map((p,g)=>p.slice(1).map((v,j)=>v^mask[g][j]));
  return {n,K,D,N,L,sw,tau,dx,dy,pad,padB,A,B,r,ratio,mask,e};
}
function extract(t) {
  const {n,K,D,N,L,sw,pad,padB,dx,dy,r,mask,e,A,B}=t;
  assert.equal(L.length,n);
  const x=decode(dx,n,'offset').map((v,i)=>v^pad[i]);
  const y=decode(dy,n,'offset').map((v,i)=>v^padB[i]);
  const tau=readTau(t.tau,N,Math.log2(n)+1),s=sigma(sw,N);
  const ratio=decode(t.ratio,N,'ratio');
  const slot=Array(n),buckets=layout(n,K,N-n);
  const route=vec(N,i=>{
    const j=tau[s[i]];
    const z=mul(r[i],ratio[i]);
    assert.equal(A.z[i],z,'ratio binding');
    assert.equal(z,x[j]??1n,'tagged route');
    if(j<n) slot[j]=i;
    return j;
  });
  permutation(route,N);
  assert.deepEqual(B.z,y,'input binding');
  checkHash(A,N-n,L);checkHash(B,0,L);
  for(const keys of [x,y]) {
    assert.equal(new Set(keys).size,n);
    assert(keys.every(v=>v>1n && v<top));
  }
  const P=e.map((row,g)=>[1n,...row.map((c,j)=>c^mask[g][j])]);
  assert.equal(P.length,K);
  const w=checkBuckets(P,B,D);
  const real=vec(n,j=>{
    const i=slot[j],g=buckets[i],z=x[j];
    assert(candidates(A.h[i],K).includes(g),'valid');
    assert(r[i],'rootNZ');
    return {i,g,root:r[i],coeff:P[g].slice(1),mask:mask[g],q:pad[j]};
  });
  return {x,y,real,P,w,s,tau,buckets,ratio};
}
// Public part + mask for a single AND. Enumerate subsets in bank order.
function gate(v,m,d,fresh) {
  const full=(1<<d)-1;
  let out=fresh^(v===full?1:0);
  for(let t=1;t<=full;t++) if((t|v)===full && (t&m)===t) out^=1;
  return out;
}
function zeroTest(v,m,full,next) {
  const counts=full?[43,14,5,2,1]:[32,16,8,4,2,1];
  const tri=full?[42,14,5,1,0]:counts.map(()=>0);
  let width=full?128:64,slots=0;
  for(let l=0;l<counts.length;l++) {
    let pos=0,pub=0n,mask=0n;
    for(let j=0;j<counts[l];j++) {
      const d=j<tri[l]?3:2,f=(1<<d)-1;
      const window=x=>Number((x>>BigInt(pos))&BigInt(f));
      const fresh=Number(bit(next(),27));
      const out=gate(window(v)^(l===0?f:0),window(m),d,fresh);
      pub|=BigInt(out)<<BigInt(j);mask|=BigInt(fresh)<<BigInt(j);
      pos+=d;slots+=1<<d;
    }
    const carry=width-pos;
    assert(carry===0 || (carry===1 && l>0));
    if(carry) {
      pub|=bit(v,pos)<<BigInt(counts[l]);
      mask|=bit(m,pos)<<BigInt(counts[l]);
    }
    width=counts[l]+carry;v=pub;m=mask;
  }
  assert.equal(width,1);assert.equal(slots,full?508:252);
  return [v,m];
}
function entry(row,u) {
  const {root,coeff,mask}=row;
  let p=1n,a=1n,value=1n;
  for(let j=0;j<coeff.length;j++) {
    p=mul(p,root);a=mul(a,u);
    const mixed=mul(p,mask[j]),e=coeff[j]^mask[j];
    value^=mul(a,mixed^mul(p,e));
  }
  return value;
}
const addShare=(a,b)=>a.map((u,i)=>u^b[i]);
const scaleShare=(a,c)=>a.map(x=>mul(x,c));
function owned(v,k,m,side=0) {
  const left=m^mul(k[0],v),right=m^mul(k[1],v);
  return side===0?[v,0n,left,right]:[0n,v,left,right];
}
function open(a,k) {
  const v=a[0]^a[1];
  assert.equal(a[2]^a[3],mul(k[0]^k[1],v),'authentication');
  return v;
}
function refresh(pair,R,S) {return addShare(pair,[R,R,S,S]);}
// Synthetic output group. Use the old and new tag equations separately.
// The two cross terms use independent test rows satisfying M+T=A*B.
function exportGroup(pad,old,out,next,change='') {
  const n=pad.length,ba=vec(n,()=>bit(next(),70)),bb=vec(n,()=>bit(next(),71));
  const blocks=[pad.concat(ba),bb].map((values,p)=>{
    const v=[next(),...values];
    const f=v.map(x=>owned(x,old,next(),p));
    const g=v.map((x,i)=>{
      const flip=(p===0 && ((i===0 && change==='constant') || (i===1 && change==='pad')
        || (i===n+1 && change==='bitA'))) || (p===1 && i===1 && change==='bitB');
      return owned(flip?x^1n:x,out,next(),p);
    });
    return {f,g};
  });
  const eta=next();
  const fold=v=>v.reduceRight((z,y)=>addShare(scaleShare(z,eta),y),[0n,0n,0n,0n]);
  for(const {f,g} of blocks) assert.equal(open(fold(f),old),open(fold(g),out),'export fold');
  function cross(x,y) {
    const A=next(),B=next(),M=next(),T=M^mul(A,B);
    const d=x^A,e=y^B;
    return addShare(owned(M^mul(A,e)^mul(d,e),out,next()),owned(T^mul(B,d),out,next(),1));
  }
  const [a,b]=blocks;
  return vec(n,i=>{
    const oldBit=addShare(a.f[1+n+i],b.f[1+i]),newB=addShare(a.g[1+n+i],b.g[1+i]);
    const newQ=a.g[1+i];
    const local=addShare(owned(mul(newQ[0],newB[0]),out,next()),owned(mul(newQ[1],newB[1]),out,next(),1));
    const qb=addShare(local,addShare(cross(newQ[0],newB[1]),cross(newB[0],newQ[1])));
    return {oldBit,newB,newQ,qb};
  });
}
function finish(t,w,full,seed,inspectReturn) {
  const {n,N,sw,A}=t,{x,y,s,tau,ratio,P,buckets,real}=w;
  const next=stream(seed),old=[next(),next()],out=[next(),next()];
  const exported=exportGroup(real.map(row=>row.q),old,out,next);
  const dx=decode(t.dx,n,'offset'),gamma=full?1n:next();
  const k=[],m=[];
  for(let i=0;i<N;i++) {
    const g=buckets[i];
    const row={root:t.r[i],coeff:P[g].slice(1),mask:t.mask[g]};
    const value=entry(row,ratio[i]);
    assert.equal(value,at(P[g],A.z[i]),'expansion');
    const a=next(),p=mul(value,gamma);
    const [v,b]=zeroTest(p^a,a,full,next);
    assert.equal(v^b,BigInt(BigInt.asUintN(full?128:64,p)===0n));
    k.push(v);m.push(b);
  }
  const forward=arr=>traverse(sw,arr.concat(Array(2*n-N).fill(0n))).slice(0,N);
  const F=forward(m),post=forward(k),difference=Array(n);
  if(inspectReturn) inspectReturn({k,post});
  for(let i=0;i<N;i++) {
    const j=s[i],a=tau[j];
    assert.equal(post[j],k[i],'return pairing');assert.equal(F[j],m[i]);
    if(a<n) assert.equal(real[a].i,i);
  }
  for(let j=0;j<N;j++) {
    const a=tau[j];
    if(a>=n) continue;
    const bind=v=>owned(v,old,next());
    difference[a]=open(addShare(addShare(bind(F[j]),bind(post[j])),exported[a].oldBit),old);
  }
  // Independent test oracles. Neither membership nor the witness expansion
  // participates in constructing the output shares.
  const hit=new Set(y);
  const answers=vec(n,j=>{
    const {oldBit,newQ,newB,qb}=exported[j],d=dx[j];
    const original=addShare(newQ,owned(d,out,0n));
    const pair=addShare(addShare(qb,scaleShare(newB,d)),scaleShare(original,difference[j]));
    const row=real[j],b=open(oldBit,old);
    assert.equal(row.g,buckets[row.i]);
    const value=entry(row,mul(x[j],inv(row.root)));
    const flag=BigInt(value===0n);
    const wire=mul(row.q,b)^mul(x[j]^row.q,b)^mul(row.q^(x[j]^row.q),flag^b);
    assert.equal(open(pair,out),wire,'TableWitness.wire');
    const z=hit.has(x[j])?x[j]:0n;
    assert.equal(open(pair,out),z,'ideal output');
    const R=next(),S=next(),delivered=refresh(pair,R,S);
    assert.equal(open(delivered,out),z);
    for(const c of [0,1]) {
      assert.equal(delivered[c],pair[c]^R);assert.equal(delivered[2+c],pair[2+c]^S);
    }
    return z;
  });
  return answers;
}
module.exports={G,hash,candidates,project,lift,checkProjection,declarations,checkHash,makeP,serviceLabels,
  checkBuckets,switches,traverse,sigma,layout,place,fixture,extract,gate,zeroTest,entry,
  addShare,scaleShare,owned,open,refresh,exportGroup,finish};
