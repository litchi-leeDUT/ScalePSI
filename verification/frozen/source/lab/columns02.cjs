'use strict';
// Main-table interface differential, independent of the n=D single bucket.
// The test harness supplies raw columns (no tree traffic) and checks both
// final endpoint states. Everything between these two cuts crosses the wire.
const assert=require('node:assert/strict');
const {randomBytes,createHash}=require('node:crypto');
const {vec,encode,decode,mul,inverses}=require('../base/lab/field02.cjs');
const {domain,add,scale,fold}=require('../base/lab/lines06.cjs');
const {orbits,expand}=require('../base/lab/orbit10.cjs');
const {session,scoped}=require('./vole02.cjs');
const {fixed}=require('./fixed01.cjs');
const {pair}=require('./run01.cjs');
const square=x=>mul(x,x);
const fresh=n=>decode(randomBytes(16*n),n);
// Keep each 128-bit orbit intact within the 900000-coordinate limit.
const bitCap=128*7031;

function shape(caps,D,single){
  const chains=orbits(D),N=caps.reduce((a,c)=>a+c,0),C=D*caps.length,L=C+D*N;
  const expanded=chains.filter(x=>x.length>1).length;
  const count={A:C+N*(chains.length-expanded)+L+N+caps.length,
    B:C+(single?1:caps.length)+L,bits:128*expanded*N};
  return {caps,D,C,N,L,count,single,chains};
}
function fixtures({caps,D}){
  return caps.map(c=>{
    const len=(c+2)*D,b=fresh(D),a=fresh(len),s=fresh(len);
    return {A:{a,s},B:{b,s:s.map((v,i)=>v^mul(a[i],b[Math.floor(i/(c+2))]))}};
  });
}
async function endpoint(io,raw,key,params,fault){
  const {caps,D,count,single,chains}=params,A=io.role==='A';
  io.advance('correlation');
  const take=session(io,key,0n);
  const fields={A:await take('old/A/field','B',count.A),B:await take('old/B/field','A',count.B)};
  const batches=[];
  for(let left=count.bits;left>0;left-=bitCap){
    batches.push(await fixed(scoped(io,'old/orbit'),'B',Math.min(left,bitCap),A?undefined:key,batches.length));
  }
  let consumed=0;
  function nextOrbit(){
    const pool=batches[Math.floor(consumed/bitCap)];
    consumed+=128;
    return pool.take(128,1);
  }
  const ports={lines(id,p,space,n){
    assert.equal(id,'old');assert.equal(space,'field');return fields[p].take(n);
  }};
  await io.agree('ports');io.advance('preprocess');
  const {bind,coin,shift,lines,send,guard,own,constant,quadratic}=domain(io,ports,'old',key);
  const groups=caps.map((c,i)=>{
    const h=c+1,tag='g'+i+'/';
    return {c,h,L:h*D,tag,raw:raw[i],hash:x=>createHash('sha256')
      .update('ScalePSI36/left/'+io.sid+'/'+tag+D+'/'+h+'/').update(x).digest()};
  });
  // One reference for every use when single=true. Do not reopen the pad.
  for(const g of groups){
    g.b=await bind(g.tag+'b','B',D,g.raw.b);
    if(!single||g===groups[0]){
      [g.beta]=await bind(g.tag+'key','B',1,[key^BigInt(fault==='key')]);
    }else g.beta=groups[0].beta;
  }
  for(const g of groups){
    const {c,h,L,tag}=g;
    const v=await coin(tag+'project',L);
    const project=x=>v.map((u,i)=>{
      const j=Math.floor(i/h);
      return x[i+j]^mul(u,x[(h+1)*j+h]);
    });
    g.share=project(g.raw.s);
    const a=A?project(g.raw.a):[];
    const R=g.R=Array(L),guards=lines('A',D);
    guards.forEach((w,j)=>R[j*h]=w);
    const off=guards.map((w,j)=>w.v^(A?a[j*h]:0n)),corr=Array(c*(D-1));
    const roots=g.roots=a.slice(1,h);
    if(A)assert(roots.every(Boolean),'zero root');
    for(let i=0;i<c;i++){
      let x=1n;
      const values=A?vec(D,()=>x=mul(x,roots[i])):[];
      for(const chain of chains){
        const pad=chain.length===1?lines('A',1)[0]:expand(nextOrbit(),chain.length,A);
        let r=pad.v;
        off.push(r^(A?values[chain[0]-1]:0n));
        for(const [t,j] of chain.entries()){
          const ix=(j-1)*h+i+1;
          R[ix]={v:r,t:chain.length===1?pad.t:pad.t[t]};
          if(A&&j>1)corr[(j-2)*c+i]=values[j-1]^a[ix];
          r=square(r);
        }
      }
    }
    g.bytes=32+16*(off.length+corr.length);
    if(A)g.open=Buffer.concat([randomBytes(32),encode(off.concat(corr))]);
    g.commit=await io.frame(tag+'seal','A',32,A?g.hash(g.open):null);
  }
  // No left opening before the LAST lock. Use only the unshifted column t.
  for(const g of groups){
    g.u=await coin(g.tag+'shift',D);
    g.st=g.share.map((x,i)=>x^mul(g.u[Math.floor(i/g.h)],g.R[i].t));
    g.t0=await bind(g.tag+'t0','B',g.L,g.st);
  }
  const out=[];
  for(const g of groups){
    const {h,c,L,tag,R,beta,u}=g;
    if(A&&fault==='seal')g.open[32]^=1;
    const open=await io.frame(tag+'left','A',g.bytes,g.open);
    assert(g.commit.equals(g.hash(open)),'left commitment');
    const plain=decode(open.subarray(32),(g.bytes-32)/16);
    const E=plain.slice(0,D),delta=plain.slice(D+c*chains.length);
    const off=Array(L);
    E.forEach((x,j)=>off[j*h]=x);
    let at=D;
    for(let i=0;i<c;i++)for(const chain of chains){
      let x=plain[at++];
      for(const j of chain){
        off[(j-1)*h+i+1]=x^(j===1?0n:delta[(j-2)*c+i]);x=square(x);
      }
    }
    const x=R.map((w,i)=>shift('A',w,off[i]));
    if(A&&fault==='s')g.st[0]^=1n;
    const S=await bind(tag+'s','A',L,g.st);
    const B=g.b.map((w,j)=>add(w,scale(beta,u[j])));
    const T=g.t0.map((w,i)=>add(w,scale(beta,mul(u[Math.floor(i/h)],off[i]))));
    const inv=await bind(tag+'inverse','A',c,A?inverses(g.roots):null);
    const [lambda]=await coin(tag+'lambda',1);
    const f=(a,j)=>fold(a.slice(j*h,(j+1)*h),lambda);
    const xf=vec(D,j=>f(x,j));
    const z=await send(tag+'z','A',D,xf.map(w=>w.v));
    await guard(tag+'column',xf.flatMap((w,j)=>[shift('A',w,z[j]),
      add(f(S,j),add(f(T,j),scale(B[j],z[j]))) ]));
    const lhs=[],rhs=[],result=[],p=[],prod=[];
    for(let i=0;i<c;i++)for(let j=0;j<D;j++){
      const k=j*h+1+i,d=j?delta[(j-1)*c+i]:0n;
      const power=shift('A',x[k],d);
      lhs.push(x[1+i]);rhs.push(j?p.at(-1):inv[i]);result.push(j?power:constant('A',1n));
      p.push(power);prod.push(own(add(S[k],add(T[k],scale(B[j],d)))));
    }
    await quadratic(tag+'powers','A',lhs,rhs,result);
    out.push({p:p.map(own),prod,B:B.map(own),R,x,off});
  }
  fields.A.exhaust();fields.B.exhaust();batches.forEach(pool=>pool.exhaust());
  return out;
}
async function columns(context,params,raw,fault=''){
  const keys=fresh(2),[ka,kb]=keys;
  const {results:[a,b],frames,public:rec}=await pair(context,io=>
    endpoint(io,raw.map(x=>x[io.role]),io.role==='A'?ka:kb,params,fault));
  const {D,caps,count,N,L}=params;
  const k=ka^kb;
  function check(x,y){
    const v=x.v^y.v;
    assert.equal(x.t^y.t,mul(k,v),'shared MAC');return v;
  }
  for(const [j,c] of caps.entries()){
    const l=a[j],r=b[j];
    assert.deepEqual(l.off,r.off);
    for(let t=0;t<l.R.length;t++){
      assert.equal(r.R[t].t,l.R[t].t^mul(kb,l.R[t].v),'pre-open K');
      assert.equal(r.x[t].t,l.x[t].t^mul(kb,l.x[t].v),'post-open K');
    }
    const masks=l.B.map((x,t)=>check(x,r.B[t]));
    for(let i=0;i<c;i++){
      const root=l.p[i*D].v;let v=1n;
      for(let j=0;j<D;j++){
        v=mul(v,root);
        const t=i*D+j;
        assert.equal(check(l.p[t],r.p[t]),v);
        assert.equal(check(l.prod[t],r.prod[t]),mul(v,masks[j]));
      }
    }
  }
  const first=p=>frames.findIndex(x=>x.tag.endsWith(p));
  const last=p=>frames.findLastIndex(x=>x.tag.endsWith(p));
  assert(last('/key')<first('/project/commit')&&last('/b')<first('/project/commit'));
  assert(last('/seal')<first('/shift/commit')&&last('/t0')<first('/left'));
  const calls=Math.ceil(count.A/7031)+Math.ceil(count.B/7031)+Math.ceil(count.bits/bitCap);
  assert.equal(rec.counts.correlation.payload,2048*(count.A+count.B)+16*count.bits+calls*10624+64);
  const binds=frames.filter(x=>x.tag.endsWith('/key')).length;
  assert.equal(binds,params.single?1:caps.length);
  const conversion=16*(3*L+2*D*caps.length+N*params.chains.length)+
    (128+128+32+336)*caps.length+16*binds;
  assert.equal(rec.counts.preprocess.payload,conversion);
  return {context,caps,D,count,binds,locks:L,products:N*D,...rec};
}
module.exports={shape,fixtures,columns};
