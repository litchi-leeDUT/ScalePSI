'use strict';
// Adapters operate on already separated local projections. Only V has k.
// The high-half public bucket constant is applied exactly once at binding.
const assert=require('node:assert/strict');
const {mul,vec}=require('../base/lab/field02.cjs');
const {linear}=require('../base/lab/lines06.cjs');
const {embedding}=require('../base/lab/supply06.cjs');
const {lift}=require('./bits04.cjs');
function hashPad(rows){
  assert.equal(rows.length,128);
  return [lift(rows),lift(rows.slice(0,9)),lift(rows.slice(9,18))];
}
function hashShift(pad,d,key){
  assert(d>=0n&&d<1n<<128n);
  const shifts=[d,d&511n,512n^((d>>9n)&511n)];
  return pad.map(({v,t},i)=>key===undefined?{v:v^shifts[i],t}:{v,t:t^mul(key,shifts[i])});
}
// v32 Pack32.cs uses the highest pivot. The previous small fixture uses
// lowest pivots. Rebuild v32's completion separately from the common enc.
function pack32(){
  const {enc}=embedding(),basis=[];
  function insert(v,w,add=true){
    while(v){
      const k=v.toString(2).length-1;
      if(!basis[k]){
        assert(add);
        basis[k]=[v,w];return true;
      }
      v^=basis[k][0];w^=basis[k][1];
    }
    if(!add)return w;
    assert.equal(w,0n);return false;
  }
  for(let i=0;i<32;i++)for(let j=0;j<32;j++)
    insert(mul(enc[i],enc[j]),i===j?1n<<BigInt(i):0n);
  const rank=basis.filter(Boolean).length;
  for(let i=0;i<128;i++)if(!basis[i])insert(1n<<BigInt(i),0n);
  const dec=vec(128,i=>insert(1n<<BigInt(i),0n,false));
  function map(row,x){
    let v=0n;
    for(const z of row){if(x&1n)v^=z;x>>=1n;}
    assert.equal(x,0n);return v;
  }
  const decode=x=>map(dec,x),encode=x=>map(enc,x);
  basis.length=0;
  const columns=enc.map(v=>mul(v,v));
  for(const v of columns)assert(insert(v,0n));
  for(let i=0;i<128;i++){
    const v=(1n<<BigInt(i))^map(columns.slice(0,32),dec[i]);
    assert.equal(decode(v),0n);
    if(insert(v,0n))columns.push(v);
  }
  assert.equal(columns.length,128);
  return {encode,decode,columns,rank};
}
function decodeMask(rows,code){
  assert.equal(rows.length,128);
  for(const w of rows)assert(w.v===0n||w.v===1n);
  return {bits:rows.slice(0,32),kernel:linear(rows.slice(32),code.columns.slice(32)),
    whole:linear(rows,code.columns)};
}
module.exports={hashPad,hashShift,pack32,decodeMask};
