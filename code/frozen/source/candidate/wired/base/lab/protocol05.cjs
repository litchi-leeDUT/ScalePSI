'use strict';
// One bucket, D=n, Alice's original order. Local inputs and shares only.
// No Set membership oracle, expected overlap, or public fixture seed in this module.
const crypto=require('node:crypto');
const {vec,top,mul,inverses,encode,decode,times}=require('./field02.cjs');
const {requireOK}=require('./config05.cjs');
const {generate,bit,set,packed,size}=require('./pool05.cjs');
const fresh=n=>decode(crypto.randomBytes(16*n),n);
const bits=n=>{const b=crypto.randomBytes(size(n));return vec(n,i=>BigInt(bit(b,i)));};
const add=(x,y)=>({v:x.v^y.v,t:x.t^y.t});
const scale=(x,k)=>({v:mul(x.v,k),t:mul(x.t,k)});
const xor=(a,b)=>a.map((x,i)=>x^b[i]);
function digest(addr,...chunks){
  const h=crypto.createHash('sha256').update(addr);
  for(const x of chunks)h.update(x);
  return h.digest();
}
function pack(values) {
  const b=Buffer.alloc(size(values.length));
  values.forEach((v,i)=>{requireOK(v===0n||v===1n,'bit share');set(b,i,Number(v));});
  return b;
}
// Indices in the local bit bank. All fresh output masks are independent,
// so all pair products can precede all triples, including across layers.
function layout(n) {
  const g=[43,14,5,2,1],tri=[42,14,5,1,0];
  const layers=g.map(()=>[]),pairs=[],triples=[],last=[];
  const base=193*n;
  for(let i=0;i<n;i++){
    let next=193*i;
    let row=vec(128,()=>next++);
    for(let l=0;l<5;l++){
      let at=0;
      const after=[];
      for(let j=0;j<g[l];j++){
        const a=row[at++],b=row[at++],m=next++;
        const ab=base+pairs.length;
        pairs.push([a,b]);
        const bank=[m,a,b,ab];
        if(j<tri[l]){
          const c=row[at++],ac=base+pairs.length;
          pairs.push([a,c],[b,c]);
          bank.push(c,ac,ac+1,base+189*n+triples.length);
          triples.push([ab,c]);
        }
        layers[l].push(bank);after.push(m);
      }
      requireOK(at<=row.length&&row.length-at<=1,'carry');
      if(at<row.length)after.push(row[at]);
      row=after;
    }
    requireOK(row.length===1&&next===193*(i+1),'gate layout');
    last.push(row[0]);
  }
  requireOK(pairs.length===189*n&&triples.length===62*n,'subsets');
  return {pairs,triples,layers,last};
}
async function prepare(io,n,key,omega,pools) {
  const alice=io.role==='A',zero=m=>Array(m).fill(0n);
  const qa=alice?fresh(n).map(x=>x&(top-1n)):zero(n);
  const qb=alice?zero(n):fresh(n).map(x=>x&(top-1n));
  const r=alice?fresh(n):zero(n),mask=alice?zero(n):fresh(n);
  if(alice)requireOK(r.every(Boolean),'zero root');
  const powers=r.flatMap(x=>{let a=1n;return vec(n,()=>a=mul(a,x));});
  const mixed=await pools.A.cross('mixed',powers,vec(n*n,i=>mask[i%n]),128);
  const b=bits(n);
  const qbStar=xor(qa.map((x,i)=>x*b[i]),await pools.A.cross('output',qa,b));
  const circuit=layout(n);
  const bank=bits(193*n);
  async function products(label,links) {
    const x=links.map(([i])=>bank[i]),y=links.map(([,i])=>bank[i]);
    const ab=await pools.A.cross(label,x,y,1,true),ba=await pools.B.cross(label,x,y,1,true);
    bank.push(...xor(ab,ba).map((c,i)=>c^(x[i]&y[i])));
  }
  await products('pair',circuit.pairs);
  await products('triple',circuit.triples);
  // Authenticate raw XOR shares. The two cross terms plus local products
  // sum to (keyA+keyB)*(valueA+valueB). Internal and export keys differ.
  async function auth(label,k,width,...arrays) {
    const v=arrays.flat(),keys=Array(v.length).fill(k);
    const ab=await pools.A.cross(label,keys,v,width),ba=await pools.B.cross(label,keys,v,width);
    let i=0;
    return arrays.map(a=>a.map(x=>{
      const t=mul(k,x)^ab[i]^ba[i];i++;
      return {v:x,t};
    }));
  }
  const [xPad,yPad,p,prod,B,h]=await auth('oldFields',key,128,qa,qb,powers,mixed,mask,alice?zero(n):fresh(n));
  const [gate,oldBit]=await auth('oldBits',key,1,bank,b);
  const [outQ,outProduct]=await auth('newFields',omega,128,qa,qbStar);
  const [outBit]=await auth('newBits',omega,1,b);
  pools.A.exhaust();pools.B.exhaust();
  const entry=vec(n,i=>{
    let w={v:0n,t:0n};
    for(let j=0;j<128;j++)w=add(w,scale(gate[193*i+j],1n<<BigInt(j)));
    return w;
  });
  return {xPad,yPad,p,prod,B,h,gate,oldBit,outQ,outBit,outProduct,entry,circuit};
}
async function seal(io,label,residual,scope='old') {
  const value=encode(residual),salt=crypto.randomBytes(32);
  const commit=(role,s)=>digest('SP05/'+io.sid+'/'+scope+'/residue/'+label+'/'+residual.length+'/'+role+'/',s,value);
  const peer=await io.both(label+'/MAC.digest',commit(io.role,salt));
  await io.both(label+'/MAC.salt',salt,s=>requireOK(peer.equals(commit(io.peer,s)),'residue'));
}
async function opening(io,key,label,w,field=false) {
  const n=w.length,own=w.map(x=>x.v);
  const peer=await io.both(label,field?encode(own):pack(own),b=>{if(!field)packed(b,n);});
  const z=xor(own,field?decode(peer,n):vec(n,i=>BigInt(bit(peer,i))));
  await seal(io,label,w.map((x,i)=>x.t^mul(key,z[i])));
  return z;
}
function atPoint(ys,s) {
  const top=[],bottom=[];
  for(let i=0;i<ys.length;i++){
    let a=ys[i],b=1n;
    for(let j=0;j<ys.length;j++)if(j!==i){
      a=mul(a,s^BigInt(j));b=mul(b,BigInt(i^j));
    }
    top.push(a);bottom.push(b);
  }
  return inverses(bottom).reduce((v,x,i)=>v^mul(top[i],x),0n);
}
// Specialized one-bucket relation: prod(y+a) = prod(y) * P(a).
// B holds each line (v,m), A only its evaluation at A's old key.
// Degree n+1 cancels on honest inputs. n fresh lines mask the response.
async function coefficientCheck(io,key,pre,dy,e) {
  const alice=io.role==='A',n=e.length;
  const buf=await io.frame('alpha','A',16,alice?encode([fresh(1)[0]|top]):null);
  const alpha=decode(buf,1,'point')[0];
  function evaluate(s) {
    const line=(w,d=0n)=>alice?w.t^mul(key,d):w.t^mul(key,w.v)^mul(s,w.v^d);
    let lhs=s,rhs=1n,poly=s,a=1n,hide=0n;
    for(let i=0;i<n;i++){
      const y=line(pre.yPad[i],dy[i]);
      lhs=mul(lhs,y^mul(s,alpha));rhs=mul(rhs,y);
      a=mul(a,alpha);poly^=mul(a,line(pre.B[i],e[i]));
      hide=mul(hide,s)^line(pre.h[i]);
    }
    return lhs^mul(rhs,poly)^hide;
  }
  const msg=await io.frame('Bob.response','B',16*(n+1),alice?null:encode(vec(n+1,i=>evaluate(BigInt(i)))));
  if(alice)requireOK(atPoint(decode(msg,n+1),key)===evaluate(key),'coefficient proof');
}
async function zeroTest(io,key,pre,v,pub) {
  let row=v.map(x=>x^(2n*top-1n));
  for(const [l,layer] of pre.circuit.layers.entries()){
    const g=layer.length/v.length,shift=[];
    const posts=layer.map((slots,j)=>{
      const i=Math.floor(j/g),at=shift[i]??0;
      const full=slots.length-1;
      const a=Number((row[i]>>BigInt(at))&BigInt(full));
      shift[i]=at+(full===7?3:2);
      let w=pre.gate[slots[0]];
      if(a===full)w=add(w,pub(1n));
      for(let t=1;t<=full;t++)if((t|a)===full)w=add(w,pre.gate[slots[t]]);
      return w;
    });
    const z=await opening(io,key,'gate'+(l+1),posts);
    row=row.map((x,i)=>{
      let y=(x>>BigInt(shift[i]))<<BigInt(g);
      for(let j=0;j<g;j++)y|=z[i*g+j]<<BigInt(j);
      return y;
    });
  }
  return row.map((masked,i)=>add(add(pre.gate[pre.circuit.last[i]],pub(masked)),pre.oldBit[i]));
}
async function refresh(io,out) {
  const addr='SP05/'+io.sid+'/output/joint/refresh/'+out.length+'/';
  const seed=crypto.randomBytes(32);
  const commit=(role,s)=>digest(addr+role+'/',s);
  const c=await io.both('refresh.commit',commit(io.role,seed));
  const other=await io.both('refresh.open',seed,s=>requireOK(c.equals(commit(io.peer,s)),'refresh'));
  const order=io.role==='A'?[seed,other]:[other,seed];
  return out.map(({v,t},i)=>{
    const counter=Buffer.alloc(8);counter.writeBigUInt64LE(BigInt(i));
    const [r,s]=decode(digest(addr+'expand/',...order,counter),2);
    return {v:v^r,t:t^s};
  });
}
async function offline05(io,n,key,omega) {
  const pools={A:await generate(io,'A',n),B:await generate(io,'B',n)};
  io.advance('preprocess');
  return prepare(io,n,key,omega,pools);
}
async function execute(io,values,offline=offline05) {
  io.advance('correlation');
  const alice=io.role==='A',n=values.length,[key,omega]=['k','omega'].map(x=>require('../../../registry.cjs').key('anchor/'+x+'/'+io.role));
  const pub=(x,k=key)=>({v:alice?x:0n,t:mul(k,x)});
  const pre=await offline(io,n,key,omega);
  await io.agree('prepared');
  io.advance('online');
  const offsets=async (side,pad)=>decode(await io.frame('input',side,16*n,
    io.role===side?encode(values.map((x,i)=>x^pad[i].v)):null),n,'offset');
  const d=await offsets('A',pre.xPad),dy=await offsets('B',pre.yPad);
  const inv=alice?inverses(vec(n,i=>pre.p[i*n].v)):inverses(values);
  const ratio=decode(await io.frame('ratio','A',16*n,
    alice?encode(values.map((x,i)=>mul(x,inv[i]))):null),n,'ratio');
  const coeff=alice?null:inv.reduce((p,c)=>times(p,[1n,c]),[1n]).slice(1);
  const e=decode(await io.frame('coeff','B',16*n,
    alice?null:encode(coeff.map((c,i)=>c^pre.B[i].v))),n);
  await seal(io,'inputCheck',d.map((x,i)=>pre.xPad[i].t^mul(key,x)^mul(pre.p[i*n].t,ratio[i])));
  await coefficientCheck(io,key,pre,dy,e);
  const entry=ratio.map((u,i)=>{
    let a=1n,w=add(pub(1n),pre.entry[i]);
    for(let j=0;j<n;j++){
      const k=i*n+j;
      a=mul(a,u);
      w=add(w,scale(add(pre.prod[k],scale(pre.p[k],e[j])),a));
    }
    return w;
  });
  const v=await opening(io,key,'entry',entry,true);
  const diff=await zeroTest(io,key,pre,v,pub);
  const c=await opening(io,key,'last',diff);
  const raw=c.map((z,i)=>add(add(pre.outProduct[i],scale(pre.outBit[i],d[i])),
    scale(add(pre.outQ[i],pub(d[i],omega)),z)));
  const result=await refresh(io,raw);
  const ledger=await io.complete();
  return {ledger,delivery:encode([omega,...result.flatMap(w=>[w.v,w.t])])};
}
module.exports={execute,layout,seal,opening};
