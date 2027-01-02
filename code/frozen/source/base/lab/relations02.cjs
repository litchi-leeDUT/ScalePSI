'use strict';
// Audit Local.cs Point/HashProof/Chain/Pair by homogeneous evaluation.
// The degree-34 coefficient is independently recovered from 35 evaluations.
// All (v,m,k) triples coexist in memory solely for this local algebra check.
const assert=require('node:assert/strict');
const {vec,top,mul,pow,sum,at,inverses,encode,decode,stream}=require('./field02.cjs');
const {G,project,checkProjection}=require('./acceptance.cjs');
const block=32, d=34;
const lineAdd=(a,b)=>a.map((v,j)=>v^b[j]);
const scale=(a,t)=>a.map(v=>mul(v,t));
function lines(secret,next) {
  function bind(v,m=next()) {return [v,m,m^mul(secret,v)];}
  function hashLines(h,K) {
    const r=next(),tags=vec(128,next);
    const values=checkProjection(r,r^h,tags,secret,K);
    const m=project(tags,Math.log2(K/2));
    return values.map((v,i)=>bind(v,m[i]));
  }
  return {bind,constant:v=>bind(v,0n),hashLines};
}
const chunks=xs=>vec(Math.ceil(xs.length/block),j=>xs.slice(j*block,(j+1)*block));
function chain(terms,bind) {
  let end=1n;
  const blocks=chunks(terms).map(row=>{
    for(const x of row) end=mul(end,x[0]);
    return {row,bound:bind(end)};
  });
  return function residuals({s,E,b},out) {
    let start=s;
    for(const {row,bound} of blocks) {
      let v=start;
      for(let j=0;j<block;j++) v=mul(v,j<row.length?E(row[j]):s);
      start=E(bound);
      out.push(mul(s,v^mul(start,b)));
    }
    return start;
  };
}
function pair(l,r,bind,q0) {
  const left=chain(l,bind),right=chain(r,bind);
  return (z,out)=>{
    const a=left(z,out),b=right(z,out);
    if(q0) out.push(mul(mul(a,mul(z.s,z.s))^mul(pow(z.E(q0),2),b),pow(z.s,31)));
    else out.push(mul(a^b,z.high));
  };
}
function hashProof(table,L,pads,t,{bind,hashLines},K,keys) {
  const {z,w,h,q}=table;
  const Q=q.map(v=>bind(v)),g=G(t),C=pow(t^1n,pads),HC=mul(C,1n^mul(g,at(L,t)));
  let a=1n,u=0n,v=0n;
  const triples=h.map(x=>hashLines(x,K));
  const blocks=chunks(z.map((x,j)=>[keys[j],bind(w[j]),triples[j][0]])).map(row=>{
    assert.equal(row.length,block);
    for(const [x,b,y] of row) {
      const r=t^x[0],s=mul(a,b[0]);
      v=mul(v,r)^mul(s,y[0]);u=mul(u,r)^s;a=mul(a,r);
    }
    return {row,end:[bind(a),bind(u),bind(v)]};
  });
  function run({s,b,high,E},out) {
    let A=s,U=0n,V=0n;
    for(const {row,end} of blocks) {
      V=mul(V,s);
      for(const [x,y,h] of row) {
        const r=mul(t,s)^E(x),tmp=mul(A,E(y));
        V=mul(V,r)^mul(tmp,E(h));U=mul(U,r)^tmp;A=mul(A,r);
      }
      const [ea,eu,ev]=end.map(E);
      out.push(mul(A^mul(b,ea),s),mul(U^mul(b,eu),s),V^mul(high,ev));
      A=ea;U=eu;V=ev;
    }
    const qt=mul(t^1n,E(Q[0]))^mul(t,E(Q[1]));
    out.push(mul(U^mul(C,s),high),mul(b,mul(mul(g,V),s)^mul(HC,mul(s,s))^mul(qt,A)));
  }
  return {run,blocks,Q,triples};
}
function build(t,w,flags,kind,secret,next) {
  const ports=lines(secret,next),{bind,constant}=ports;
  const tp=decode(encode([top|next()]),1,'point')[0],a=next(),xi=next();
  const add=(x,y)=>lineAdd(x,constant(y));
  const label=(x,h)=>add(lineAdd(x,scale(h,xi)),a);
  const {n,N,K,A,B,L}=t;
  if(kind==='Bob') {
    const keys=t.padB.map((r,j)=>add(bind(r),w.y[j]^r));
    const hp=hashProof(B,L,0,tp,ports,K,keys);
    const left=w.P.map((_,g)=>{
      const x=a^mul(xi,BigInt(g));
      let z=constant(0n);
      for(let j=t.D;j>=1;j--) {
        const coeff=add(bind(t.mask[g][j-1]),t.e[g][j-1]);
        z=scale(lineAdd(z,coeff),x);
      }
      return add(z,1n);
    });
    const right=keys.flatMap((y,j)=>hp.triples[j].slice(1).map(g=>label(y,g)));
    const dup=pair(left,right,bind,hp.Q[0]);
    return {hp,run(z,r){hp.run(z,r);dup(z,r);}};
  }
  const ret=kind==='Return';
  assert(ret || kind==='Alice');
  const slots=ret?flags.k.map(constant):t.r.map((r,i)=>scale(bind(r),w.ratio[i]));
  const hp=ret?null:hashProof(A,L,N-n,tp,ports,K,slots);
  const originals=t.pad.map((r,j)=>add(bind(r),w.x[j]^r));
  const target=ret?flags.post.map(v=>bind(v)):w.tau.map(j=>j<n?originals[j]:constant(1n));
  const route=pair(slots.map((v,i)=>label(v,bind(BigInt(w.s[i])))),
    target.map((v,j)=>label(v,constant(BigInt(j)))),bind);
  const choices=ret?[]:hp.triples.map(row=>row.slice(1));
  return {hp,run(z,out) {
    if(hp) hp.run(z,out);
    route(z,out);
    if(ret) return;
    const factor=pow(z.s,31);
    for(let i=0;i<N;i++) {
      const g=mul(BigInt(w.buckets[i]),z.s),[l,r]=choices[i];
      out.push(mul(factor,mul(z.E(slots[i])^z.s,mul(z.E(l)^g,z.E(r)^g))));
    }
  }};
}
// Precompute public Lagrange denominators in one batch, including point 34
// for an external measurement of the top coefficient, outside the message.
function interpolation(n) {
  const pts=vec(n,BigInt);
  const weights=inverses(pts.map(i=>pts.reduce((a,j)=>i===j?a:mul(a,i^j),1n)));
  return {
    leading:ys=>sum(ys.map((v,i)=>mul(v,weights[i]))),
    eval(ys,x) {
      assert.equal(ys.length,n);
      return sum(ys.map((y,i)=>mul(mul(y,weights[i]),
        pts.reduce((a,j)=>pts[i]===j?a:mul(a,x^j),1n))));
    }
  };
}
const msgInterp=interpolation(d),probe=interpolation(d+1);
function audit(t,w,flags,kind,secret,seed,change='') {
  const next=stream(seed),proof=build(t,w,flags,kind,secret,next);
  if(change==='boundary') {
    const end=proof.hp.blocks[0].end;
    end[2]=lineAdd(end[2],lines(secret,next).constant(1n));
  }
  const pads=vec(d-1,()=>lines(secret,next).bind(next()));
  const rho=next();
  function residuals(s,E) {
    const b=pow(s,block),out=[];
    proof.run({s,b,high:mul(b,s),E},out);
    return out;
  }
  function evaluate(s,verifier) {
    const E=verifier?w=>w[2]:w=>w[1]^mul(s,w[0]);
    return at(residuals(s,E).reverse(),rho)^at(pads.map(E),s);
  }
  // Evaluate at the leading homogeneous coordinates, with all tags erased.
  const raw=residuals(1n,w=>w[0]),leading=at(raw.slice().reverse(),rho);
  const vals=vec(d+1,i=>evaluate(BigInt(i),false));
  assert.equal(probe.leading(vals),leading,'degree-34 coefficient');
  const bytes=encode(vals.slice(0,d));
  if(change==='response') bytes[0]^=1;
  const msg=decode(bytes,d);
  const received=msgInterp.eval(msg,secret);
  const checked=evaluate(secret,true);
  assert.equal(checked,evaluate(secret,false),'verifier key column');
  return {M:raw.length,rawOK:raw.every(v=>!v),nonzeroTop:!!leading,accepted:received===checked};
}
function budget(n,N,K,D) {
  const blocks=t=>Math.ceil(t/block);
  assert(n%block===0 && N%block===0);
  const counts=[3*blocks(N)+2+2*blocks(N)+1+N,
    3*blocks(n)+2+blocks(K)+blocks(2*n)+1,2*blocks(N)+1];
  const points=[2*(N+1),2*(n+1),N,Math.max(K*D,2*n),N];
  const fold=counts.map(M=>M-1+d);
  return {counts,points,fold,subtotal:[...points,...fold].reduce((a,b)=>a+b,0)};
}
module.exports={lines,chain,interpolation,audit,budget,build};
