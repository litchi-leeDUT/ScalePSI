'use strict';
// Single use per domain. No intermediate COT or difference is returned.
const assert=require('node:assert/strict');
const {createHash,randomBytes}=require('node:crypto');
const {bit}=require('../base/lab/pool05.cjs');
const {vec,decode}=require('../base/lab/field02.cjs');
const {scoped}=require('./vole02.cjs');
const {rotSource06,cap}=require('./bits04.cjs');
const {offsets,translate}=require('./backend05.cjs');
const word=(b,i=0)=>b.readBigUInt64LE(i)|(b.readBigUInt64LE(i+8)<<64n);
const used=new WeakMap();

function branches(rows,k,addr,salt,dest,at){
  const prefix=createHash('sha256').update(addr+'pair16/').update(salt);
  const b=Buffer.alloc(21);
  function out(i,j,x){
    b.writeUInt32LE(i);b[4]=j;
    b.writeBigUInt64LE(BigInt.asUintN(64,x),5);b.writeBigUInt64LE(x>>64n,13);
    return prefix.copy().update(b).digest().readUInt16LE();
  }
  for(const [i,{v,t}] of rows.entries()){
    if(k===undefined){
      dest.choice[at+i]=Number(v);
      dest.picked[at+i]=out(i,Number(v),t);
    }else{
      dest.first[at+i]=out(i,0,t);
      dest.second[at+i]=out(i,1,t^k);
    }
  }
  b.fill(0);
}
async function rot16(io,name,count,g=1,limit=cap,fault=''){
  assert(io.phase===1&&/^(old|new)\/rot$/.test(name)&&[1,2,3].includes(g));
  assert(Number.isSafeInteger(count)&&count>0&&count<=1e9&&Number.isSafeInteger(limit)&&limit>0&&limit<=cap);
  const seen=used.get(io)??new Set();
  assert(!seen.has(name),'spent ROT');
  seen.add(name);used.set(io,seen);
  const A=io.role==='A',words=()=>new Uint16Array(count);
  const dest=A?{first:words(),second:words()}:{choice:new Uint8Array(count),picked:words()};
  for(let j=0;j*limit<count;j++){
    const n=Math.min(limit,count-j*limit),k=A?decode(randomBytes(16),1)[0]:undefined;
    const sub=scoped(io,'6/'+name+'/'+j);
    const addr='ScalePSI36/06/'+sub.sid+'/'+name+'/'+[count,limit,j,n,g].join('/')+'/';
    const r=await rotSource06(sub,k,n,g,fault);
    const w=Math.ceil(n/8),b=await offsets(sub,'A',addr,48+w+16*n);
    const f=word(b),d=b.subarray(48,48+w);
    const rows=r.map((x,i)=>translate(x,k,BigInt(bit(d,i)),word(b,48+w+16*i),f));
    branches(rows,A?k^f:undefined,addr,b.subarray(16,48),dest,j*limit);
  }
  return dest;
}

// Two independent E components in one word. The right bit selects both.
// The unit bit (p=0) of each systematic byte determines a pair of left bytes.
function times2(C,x,y){
  return C.times(x&255,y)|(C.times(x>>>8,y)<<8);
}
async function byteRows(io,C,id,m,ot){
  const A=io.role==='A',choice=Buffer.alloc(15*m),adjust=Buffer.alloc(464*m);
  assert(Number.isSafeInteger(m)&&m>0&&['old','new'].includes(id));
  assert((A?[ot.first,ot.second]:[ot.choice,ot.picked]).every(a=>a.length===248*m),'ROT count');
  const left=[],right=[],shares=[];
  const delta=k=>ot.first[k]^ot.second[k];
  const input=j=>vec(16,i=>delta(248*j+8*i));
  const selected=(j,i)=>vec(8,p=>ot.choice[248*j+8*i+p]<<p).reduce((x,y)=>x^y);
  const codes=[];
  if(!A)for(let j=0;j<m;j++){
    const r=vec(16,i=>selected(j,i)),code=C.extend(r);
    right.push(C.from(r));codes.push(code);
    for(let i=16;i<31;i++)choice[15*j+i-16]=code[i]^selected(j,i);
  }
  const d=await io.frame(id+'/rot/d','B',choice.length,choice);
  const spare=(i,p)=>8*i+p-Math.min(16,i+1);
  if(A)for(let j=0;j<m;j++){
    const x=input(j),lo=x.map(v=>v&255),hi=x.map(v=>v>>>8);
    left.push(C.from(lo),C.from(hi));
    const a=C.extend(lo),b=C.extend(hi);
    for(let i=0;i<31;i++)for(let p=0;p<8;p++){
      const k=248*j+8*i+p,e=delta(k)^times2(C,a[i]|(b[i]<<8),1<<p);
      if(i<16&&!p)assert.equal(e,0);
      else adjust.writeUInt16LE(e,464*j+2*spare(i,p));
    }
  }
  const e=await io.frame(id+'/rot/e','A',adjust.length,adjust);
  for(let j=0;j<m;j++){
    const z=vec(31,i=>{
      let v=0;
      for(let p=0;p<8;p++){
        const k=248*j+8*i+p;
        if(A)v^=ot.first[k]^((i>=16&&bit(d,120*j+8*(i-16)+p))?delta(k):0);
        else v^=ot.picked[k]^(((i>=16||p)&&(codes[j][i]&(1<<p)))?
          e.readUInt16LE(464*j+2*spare(i,p)):0);
      }
      return v;
    });
    shares.push(C.join(z.map(x=>x&255)),C.join(z.map(x=>x>>>8)));
  }
  return {left,right,shares};
}
module.exports={rot16,branches,times2,byteRows};
