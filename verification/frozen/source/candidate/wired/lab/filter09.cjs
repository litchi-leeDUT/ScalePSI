'use strict';
// Ordered one-session use only. A passed internal key has a survival filter.
// This is not a stand-alone uniform output-key generator.
const assert=require('node:assert/strict');
const {randomBytes,createHash}=require('node:crypto');
const {Q,decode}=require('../base/lab/field02.cjs');
const {scoped}=require('./vole02.cjs');
const {filteredField,packed}=require('./packed03.cjs');
const {filteredBits,depths}=require('./bits04.cjs');
const {branches}=require('./rot06.cjs');
const {layout,joint,expand,word,project}=require('./barrier07.cjs');
const {size,limit,staging}=require('./replay08/stage.cjs');
const used=new WeakSet();
const roles=['A','B'];
function windows(items,t=10,{field=50000,binary=process.env.PSI37_TEST_WINDOWS?3584:520000,cap=process.env.PSI37_TEST_WINDOWS?65536:limit,single=field}={}){
  depths(t);
  assert(Number.isSafeInteger(cap)&&cap>0&&cap<=limit);
  const list=layout(items,1,{field,binary},single);
  const out=[];
  let group,total;
  for(const b of list){
    const need=roles.map(r=>size(b,r));
    assert(need.every(x=>x<=cap),'oversize block');
    if(!group||need.some((x,i)=>total[i]+x>cap)){
      group=[];out.push(group);total=[0,0];
    }
    const g=b.scalar==='omega'?2:1;
    const path='9/'+b.name+'/'+b.j;
    const config=single===field?[field]:[field,'single',single];
    const addr=[path,b.count,b.at,b.n,g,t,...config,binary,cap,out.length-1].join('/')+'/';
    group.push(Object.freeze({...b,path,g,t,addr}));
    need.forEach((x,i)=>total[i]+=x);
  }
  return out;
}
function prefix(sid,ws){
  assert.match(sid,/^[a-f0-9]{64}$/);
  const id=createHash('sha256').update(JSON.stringify(ws.map(w=>w.map(b=>b.addr)))).digest('hex');
  return 'ScalePSI36/09/'+sid+'/'+id+'/';
}
async function raw(io,b,k){
  if(b.kind==='bit')return filteredBits(io,b.H,k,b.n,b.g,b.t);
  if(b.g===1)return filteredField(io,b.H,k,b.n);
  const bank=await packed(io,b.H,k??0n,b.n,2);
  const rows=bank.take(b.n);bank.exhaust();return rows;
}
const stageStats=cap=>({cap,planned:0,peak:0,live:0,stored:0,replayed:0,wiped:0,windows:0});
function mergeStage(dst,s){
  dst.windows++;
  dst.peak=Math.max(dst.peak,s.peak);
  for(const k of ['planned','live','stored','replayed','wiped'])dst[k]+=s[k];
}
function candidate(t,store){
  return async function issue(io,key,omega,items,rg=1,limits={}){
    assert(io.phase===1&&roles.includes(io.role)&&rg===1&&!used.has(io),'spent or invalid');
    assert([key,omega].every(x=>typeof x==='bigint'&&x>=0n&&x<Q));
    used.add(io);
    const ws=windows(items,t,limits),base=prefix(io.sid,ws);
    const keys=new Map(),shifts=new Map(),out=Object.create(null);
    io.stage=stageStats(limits.cap??(process.env.PSI37_TEST_WINDOWS?65536:limit));
    try{
      for(const [j,blocks] of ws.entries()){
        const cache=staging(io.stage.cap);
        try{
          cache.begin(blocks,io.role);
          for(const b of blocks){
            if(io.role===b.V&&!keys.has(b.keyID))keys.set(b.keyID,
              require('../../registry.cjs').key('anchor/'+b.keyID));
            require('../../registry.cjs').begin(b); const sub=scoped(io,b.path);
            cache.put(b,await raw(sub,b,keys.get(b.keyID)));
          }
          const label='9/w'+j,addr=base+label+'/';
          const seed=await joint(scoped(io,label),addr);
          cache.unlock();
          for(const b of blocks){
            const name=addr+b.addr,x=expand(name,seed,b.len);
            if(!shifts.has(b.keyID))shifts.set(b.keyID,b.auth?0n:word(x));
            const k=keys.get(b.keyID),f=shifts.get(b.keyID),V=k!==undefined;
            const rows=project(b,cache.take(b),k,f,x);
            if(b.rot){
              const words=()=>new Uint16Array(b.count);
              const dst=out[b.name]??=(V?{first:words(),second:words()}:{choice:new Uint8Array(b.count),picked:words()});
              branches(rows,V?k^f:undefined,name,x.subarray(16,48),dst,b.at);
              keys.delete(b.keyID);shifts.delete(b.keyID);
            }else if(store&&b.name.startsWith('main/')){
              store.put(b,rows);
            }else{
              const dst=out[b.name]??={rows:[]};
              if(V&&!b.auth)dst.delta=k^f;
              for(const w of rows)dst.rows.push(w);
            }
          }
        }finally{mergeStage(io.stage,cache.close());}
      }
      // The consumer banks are still private and are NOT part of the scratch cap.
      return out;
    }catch(e){store?.abort();throw e;}
  };
}
module.exports={windows,prefix,candidate};
