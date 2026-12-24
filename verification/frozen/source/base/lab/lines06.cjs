'use strict';
const crypto=require('node:crypto');
const {vec,mul,encode,decode}=require('./field02.cjs');
const {requireOK:check}=require('./config05.cjs');
const {size,bit,set,packed}=require('./pool05.cjs');
const {seal}=require('./protocol05.cjs');
const zero={v:0n,t:0n};
const add=(x,y)=>({v:x.v^y.v,t:x.t^y.t});
const scale=(x,s)=>({v:mul(x.v,s),t:mul(x.t,s)});
const linear=(v,k)=>v.reduce((a,w,i)=>add(a,scale(w,k[i])),zero);
const fold=(v,s)=>v.reduceRight((a,w)=>add(scale(a,s),w),zero);
const value=w=>w.v;
const roles=['A','B'];
const pair=(A=zero,B=zero)=>({A,B});
const plus=(x,y)=>pair(add(x.A,y.A),add(x.B,y.B));
const weighted=(v,k)=>pair(...roles.map(r=>linear(v.map(x=>x[r]),k)));
function domain(io,ports,id,key){
  const lines=(owner,n,space='field')=>ports.lines(id,owner,space,n);
  const constant=(owner,x)=>io.role===owner?{v:x,t:0n}:{v:0n,t:mul(key,x)};
  // On a verifier's side v=0 and t already equals its local evaluation.
  const own=w=>({v:w.v,t:w.t^mul(key,w.v)});
  const join=({A,B})=>own(add(A,B));
  const shift=(owner,w,x)=>add(w,constant(owner,x));
  const tag=name=>id+'/'+name;
  async function send(name,owner,n,x){
    return decode(await io.frame(tag(name),owner,n*16,owner===io.role?encode(x):null),n);
  }
  async function bind(name,owner,n,x,space='field'){
    const pads=lines(owner,n,space),mine=io.role===owner;
    if(mine)check(x.length===n,'bind shape');
    let d;
    if(space==='bit'){
      const b=Buffer.alloc(size(n));
      if(mine)x.forEach((v,i)=>{
        check(v===0n||v===1n,'bit bind');
        set(b,i,Number(v^pads[i].v));
      });
      const wire=packed(await io.frame(tag(name),owner,b.length,b),n);
      d=vec(n,i=>BigInt(bit(wire,i)));
    }else{
      d=await send(name,owner,n,mine?x.map((v,i)=>v^pads[i].v):null);
      if(space==='key127')check(d.every(v=>v<1n<<127n),'key offset');
    }
    return pads.map((w,i)=>shift(owner,w,d[i]));
  }
  async function coin(name,n){
    const seed=crypto.randomBytes(32);
    const prefix='SP06/'+io.sid+'/'+tag(name)+'/'+n+'/';
    const hash=(r,b)=>crypto.createHash('sha256').update(prefix+r+'/').update(b).digest();
    const c=await io.both(tag(name+'/commit'),hash(io.role,seed));
    const peer=await io.both(tag(name+'/open'),seed,b=>check(c.equals(hash(io.peer,b)),'joint seed'));
    const order=io.role==='A'?[seed,peer]:[peer,seed];
    return decode(crypto.createHash('shake256',{outputLength:16*n}).update(prefix+'expand/')
      .update(Buffer.concat(order)).digest(),n);
  }
  const guard=(name,v)=>seal(io,tag(name),v.map(w=>own(w).t),id);
  // Prove x_i*y_i=z_i using two evaluations, masked by a fresh private line.
  async function quadratic(label,owner,x,y,z){
    const mine=owner===io.role,verifier=mine?io.peer:io.role;
    const mask=lines(owner,1)[0];
    const [rho]=await send(label+'/rho',verifier,1,decode(crypto.randomBytes(16),1));
    function evaluate(s){
      const at=w=>w.t^mul(w.v,s);
      let val=0n;
      for(let i=0;i<x.length;i++)val=mul(val,rho)^mul(at(x[i]),at(y[i]))^mul(s,at(z[i]));
      return val^at(mask);
    }
    const [a,b]=await send(label+'/proof',owner,2,mine?[evaluate(0n),evaluate(1n)]:null);
    if(!mine)check((a^mul(a^b,key))===evaluate(key),'quadratic');
  }
  function bits(n){
    const a=lines('A',n,'bit'),b=lines('B',n,'bit');
    return a.map((x,i)=>pair(x,b[i]));
  }
  return {io,id,key,lines,constant,own,join,shift,send,bind,coin,guard,quadratic,bits};
}
// Match the two-domain copy barrier. No output-domain multiplication is
// allowed until BOTH keyed residual checks on the same opening pass.
async function transfer(old,next,q,b){
  const n=q.length;
  const before={A:q.concat(b.map(w=>w.A)),B:b.map(w=>w.B)};
  const after={A:await next.bind('copy/q','A',n,q.map(value),'key127'),B:[]};
  for(const r of roles)after[r].push(...await next.bind('copy/bit'+r,r,n,b.map(w=>w[r].v),'bit'));
  const hide={},copy={};
  for(const r of roles){
    hide[r]=old.lines(r,1)[0];
    [copy[r]]=await next.bind('copy/hide'+r,r,1,[hide[r].v]);
  }
  const [rho]=await next.coin('copy/eta',1);
  const f=[],g=[];
  for(const r of roles){
    const a=add(hide[r],scale(fold(before[r],rho),rho));
    const z=add(copy[r],scale(fold(after[r],rho),rho));
    const [w]=await next.send('copy/value'+r,r,1,[a.v]);
    f.push(old.shift(r,a,w));g.push(next.shift(r,z,w));
  }
  await old.guard('copy/old',f);
  await next.guard('copy/new',g);
  return {x:after.A.slice(0,n).map(w=>pair(w)),y:vec(n,i=>pair(after.A[n+i],after.B[i]))};
}
module.exports={domain,transfer,roles,zero,add,scale,linear,fold,value,pair,plus,weighted};
