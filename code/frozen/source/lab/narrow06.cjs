'use strict';
// Restrict one-use random W rows to an additive kernel. All masks for a
// given (domain,holder,map) are checked together before the port barrier.
const assert=require('node:assert/strict');
const {createHash,randomBytes}=require('node:crypto');
const {bit,set,packed}=require('../base/lab/pool05.cjs');
const {vec,encode,decode,mul}=require('../base/lab/field02.cjs');
const {add,linear,scale}=require('../base/lab/lines06.cjs');
const {lift}=require('./bits04.cjs');
const tail=128;
const peer=H=>H==='A'?'B':'A';
const widths={input:1,upper:18,kernel:32};
function maps(kind,code){
  switch(kind){
    case 'input':return {D:x=>x>>127n,J:d=>d<<127n};
    case 'upper':return {D:x=>x&262143n,J:d=>d};
    case 'kernel':return {D:code.decode,J:d=>{
      let x=0n;
      for(let p=0;p<32;p++)if((d>>BigInt(p))&1n)x^=code.lift[p];
      return x;
    }};
    default:throw Error('restriction type');
  }
}
function layout({id,H,kind,n}){
  assert(['old','new'].includes(id)&&['A','B'].includes(H)&&Object.hasOwn(widths,kind));
  assert(Number.isSafeInteger(n)&&n>0&&n<=600000);
  const tag='r6/'+id+'/'+H+'/'+kind+'/';
  return [['image',H,Math.ceil(widths[kind]*(n+tail)/8)],['seed',peer(H),32],
    ['open',H,32*tail]].map(([s,role,len])=>({phase:'correlation',tag:tag+s,role,len}));
}
const claims=new WeakMap();
async function restrict(io,key,spec,raw,code,fault=''){
  const {n,H,kind}=spec,frames=layout(spec),w=widths[kind];
  const mine=io.role===H,{D,J}=maps(kind,code),len=n+tail;
  const send=(i,x)=>{const f=frames[i];return io.frame(f.tag,f.role,f.len,io.role===f.role?x:null);};
  const seen=claims.get(io)??new Set(),name=frames[0].tag;
  assert(raw.length===len&&io.phase===1&&!seen.has(name),'restriction pool');
  seen.add(name);claims.set(io,seen);
  const image=Buffer.alloc(frames[0].len);
  if(mine)raw.forEach(({v},j)=>{
    let x=D(v);
    for(let i=0;i<w;i++,x>>=1n)set(image,j*w+i,Number(x&1n));
    assert.equal(x,0n);
  });
  if(mine&&fault==='image')image[0]^=1;
  const off=packed(await send(0,image),w*len);
  const rows=raw.map(({v,t},j)=>{
    let d=0n;
    for(let i=w-1;i>=0;i--)d=(d<<1n)^BigInt(bit(off,j*w+i));
    return mine?{v:v^J(d),t}:{v:0n,t:t^mul(key,J(d))};
  });
  const seed=await send(1,mine?null:randomBytes(32));
  const coins=createHash('shake256',{outputLength:16*n})
    .update('ScalePSI36/narrow/'+io.sid+'/'+name+'/'+n+'/').update(seed).digest();
  const folds=vec(tail,j=>{
    let {v,t}=rows[n+j];
    for(let i=0;i<n;i++)if(bit(coins,i*tail+j)){v^=rows[i].v;t^=rows[i].t;}
    return {v,t};
  });
  const msg=mine?encode(folds.flatMap(z=>[z.v,z.t])):null;
  if(mine&&fault==='tag')msg[16]^=1;
  const pairs=decode(await send(2,msg),tail*2);
  if(!mine){
    let bad=0n;
    for(let j=0;j<tail;j++){
      const x=pairs[2*j],y=pairs[2*j+1];
      bad|=D(x)|(folds[j].t^y^mul(key,x));
    }
    assert(bad===0n,'restricted opening');
  }
  return rows.slice(0,n);
}
function hashLines(upper,bits){
  assert.equal(bits.length,18);
  const left=lift(bits.slice(0,9)),right=lift(bits.slice(9));
  return {full:add(upper,add(left,scale(right,512n))),left,right};
}
function maskLine(kernel,bits,code){
  assert.equal(bits.length,32);
  return add(kernel,linear(bits,code.lift));
}
module.exports={maps,widths,restrict,hashLines,maskLine,layout,tail};
