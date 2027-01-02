'use strict';
// Private staging in a worker, bounded before the first OT. No spill files.
// The verifier only needs t. A bit holder needs one packed bit plus t.
const assert=require('node:assert/strict');
const {word,generate}=require('../barrier07.cjs');
const {Q}=require('../../base/lab/field02.cjs');
const limit=8*1024*1024;
function putWord(buf,at,x){
  assert(typeof x==='bigint'&&0n<=x&&x<Q);
  buf.writeBigUInt64LE(BigInt.asUintN(64,x),at);
  buf.writeBigUInt64LE(x>>64n,at+8);
}
const size=(b,role)=>16*b.n+(role===b.H?b.width:0);
function staging(cap=limit){
  assert(Number.isSafeInteger(cap)&&cap>0&&cap<=limit);
  let state='new',plan,role;
  const buffers=[],stats={cap,planned:0,peak:0,live:0,stored:0,replayed:0,wiped:0};
  function clear(i){
    const buf=buffers[i];
    if(buf){
      buf.fill(0);stats.live-=buf.length;stats.wiped+=buf.length;
      buffers[i]=null;
    }
  }
  return {
    begin(blocks,side){
      assert(state==='new'&&blocks.length&&['A','B'].includes(side),'cache session');
      role=side;plan=blocks;
      stats.planned=plan.reduce((n,b)=>n+size(b,role),0);
      assert(stats.planned<=cap,'cache cap');
      state='write';
    },
    put(b,rows){
      assert(state==='write'&&plan[stats.stored]===b&&rows.length===b.n,'cache write');
      const buf=Buffer.alloc(size(b,role)),p=16*b.n;
      buffers.push(buf);stats.live+=buf.length;stats.peak=Math.max(stats.live,stats.peak);
      for(let i=0;i<b.n;i++){
        const {v,t}=rows[i];
        putWord(buf,16*i,t);
        if(role===b.V)assert(v===0n);
        else if(b.kind==='bit'){
          assert(v===0n||v===1n);buf[p+(i>>3)]|=Number(v)<<(i&7);
        }else putWord(buf,p+16*i,v);
      }
      stats.stored++;
    },
    unlock(){
      assert(state==='write'&&stats.stored===plan.length,'incomplete');
      state='read';
    },
    take(b){
      const j=stats.replayed;
      assert(state==='read'&&j<plan.length&&plan[j]===b,'cache order');
      const buf=buffers[j],p=16*b.n;
      const out=Array.from({length:b.n},(_,i)=>({
        t:word(buf,16*i),v:role===b.V?0n:b.kind==='bit'?
          BigInt((buf[p+(i>>3)]>>(i&7))&1):word(buf,p+16*i)
      }));
      clear(j);stats.replayed++;
      return out;
    },
    close(){
      for(let i=0;i<buffers.length;i++)clear(i);
      state='closed';
      return {...stats};
    }
  };
}
async function staged(io,key,omega,items,rg,limits){
  const cache=staging();
  try{return await generate(io,key,omega,items,rg,limits,cache);}
  finally{io.stage=cache.close();}
}
module.exports={staging,staged,limit,size};
