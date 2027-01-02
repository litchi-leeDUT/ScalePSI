'use strict';
const assert=require('node:assert/strict');
const {vec}=require('../base/lab/field02.cjs');
const {layout}=require('../base/lab/protocol05.cjs');
const {extend}=require('../base/lab/ot09.cjs');
const {recipe,bank,byteCode,trees}=require('../base/lab/ports09.cjs');
const {domain,transfer,linear}=require('../base/lab/lines06.cjs');
const {supply,bitProducts,embedding}=require('../base/lab/supply06.cjs');
const {session,scoped}=require('./vole02.cjs');
const {shape,pool:tablePool,convert}=require('./columns03.cjs');
const {fixed}=require('./fixed01.cjs');
const {bits,rawTree,lift}=require('./bits04.cjs');

// Reuse the checked field conversion unchanged. Only nontrivial chains
// receive a binary source. Length-one chains remain packed field rows.
async function orbitPool(io,key,params,limit){
  const {count,g}=params;
  assert(count.bits>0&&params.mode==='orbit');
  const fields=await tablePool(io,key,{...params,count:{...count,bits:0}});
  const b=await bits(io,'orbit','A',io.role==='B'?key:undefined,count.bits,g,limit);
  return {ports:fields.ports,nextOrbit:()=>b.take(128),exhaust(){fields.exhaust();b.exhaust();}};
}
async function generate(io,n,key,omega,params,g){
  const plan=recipe(n),raw={},local={},take=session(io,key,omega);
  const sum=xs=>xs.reduce((a,x)=>a+x.count*(x.width||1),0);
  const shorts=plan.filter(x=>!x.width);
  assert(shorts.every(x=>x.sender==='A'));
  const rot=await extend(io,'A',sum(shorts));
  for(const x of shorts)raw[x.label]=rot.take(x.count);
  rot.exhaust();
  raw.tree0=await rawTree(io,n,0);
  for(const id of ['old','new'])for(const H of ['A','B']){
    const ports=plan.filter(x=>x.label.startsWith(id+'/'+H+'/')&&[1,127].includes(x.width));
    const V=io.role===H?io.peer:io.role;
    assert(ports.every(x=>x.sender===V));
    const count=sum(ports),k=io.role===V?(id==='old'?key:omega):undefined;
    // The small fixture has only 8 and 1024 new coordinates. Use one
    // designated extension on each side, avoiding a tiny tree batch.
    let b;
    if(count<4096){
      const f=await fixed(scoped(io,'small4/'+id),V,count,k);
      b=bank(f.take(count,1));f.exhaust();
    }else b=await bits(io,id,H,k,count,g);
    for(const x of ports){
      const rows=x.width===1?b.take(x.count):vec(x.count,()=>lift(b.take(127)));
      local[x.label]=bank(rows);
    }
    b.exhaust();
  }
  for(const x of plan.filter(x=>x.width===128)){
    const [id,H,type]=x.label.split('/');
    const count=x.count-(id==='old'&&type==='field'?params.count[H]:0);
    const lines=await take(x.label,x.sender,count);
    if(type==='field')local[x.label]=lines;else raw[x.label]=lines;
  }
  return {
    lines:(id,H,space,n)=>local[id+'/'+H+'/'+space].take(n),
    port(label){
      assert(Object.hasOwn(raw,label));const x=raw[label];delete raw[label];return x;
    },
    exhaust(){for(const p of Object.values(local))p.exhaust();assert(!Object.keys(raw).length);}
  };
}
// Same single-bucket graph and guards as offline03. Keep its 127-bit
// output copy and original full-width zero test distinct from v32.
async function offline(io,n,key,omega,g=2){
  const params=shape([n],n,'flat',g);
  const ports=await generate(io,n,key,omega,params,g);
  const table=await tablePool(io,key,params);
  await io.agree('ports');
  io.advance('preprocess');
  const old=domain(io,ports,'old',key),next=domain(io,ports,'new',omega);
  const C=byteCode(),code=embedding(),circuit=layout(n);
  const count=Math.ceil(circuit.pairs.length/32)+Math.ceil(circuit.triples.length/32);
  const pool=await supply(old,C,ports,count);
  const bank=old.bits(193*n);
  await bitProducts(old,pool,code,'pair',bank,circuit.pairs);
  await bitProducts(old,pool,code,'triple',bank,circuit.triples);
  pool.exhaust();
  const gate=bank.map(old.join),unit=vec(128,j=>1n<<BigInt(j));
  const entry=vec(n,i=>linear(gate.slice(193*i,193*i+128),unit));
  const q=old.lines('A',n,'key127'),bits=old.bits(n);
  const {x,y}=await transfer(old,next,q,bits);
  const output=await supply(next,C,ports,n);
  const product=await output.multiply('product',x,y);
  output.exhaust();
  const {left:a,right:b,shares:s}=await trees(io,C,n,ports.port('tree0'));
  const [{p,prod,B}]=await convert(io,key,[{a,b,s}],params,table);
  const yPad=old.lines('B',n,'key127').map(old.own),h=old.lines('B',n).map(old.own);
  ports.exhaust();
  return {p,prod,B,xPad:q.map(old.own),yPad,h,gate,oldBit:bits.map(old.join),
    outQ:x.map(next.join),outBit:y.map(next.join),outProduct:product.map(next.join),entry,circuit};
}
module.exports={offline,orbitPool};
