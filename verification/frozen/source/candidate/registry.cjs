'use strict';
const a=require('node:assert/strict');
let role,store,curr,stage=0,idx=0,plan,raw;
function prepare(who,tape,blocks){
  a(!store);
  role=who;raw=tape;plan=blocks;store=new Map();
  for(const [id,sender,m,delta,choices,tags] of tape){
    a(!store.has(id)&&tags.length===m*32);
    a(sender===role?delta!==null&&choices===null:delta===null&&choices.length===m/4);
    store.set(id,{sender,m,delta:delta===null?undefined:BigInt('0x'+delta),at:0,
       choices:choices===null?null:Buffer.from(choices,'hex'),tags:Buffer.from(tags,'hex')});
  }
}
function key(id){const x=store.get(id);a(x&&x.sender===role);return x.delta;}
function begin(b){
  a(stage===0&&plan[idx++].addr===b.addr);curr=b;stage=1;
}
function inner(){a(stage===1);return key('inner/'+curr.path);}
function take(io,sender,count,delta,cursor){
  a(io.role===role&&io.phase===1&&stage>0);
  const tree=stage===1,entry=store.get(tree?'inner/'+curr.path:'anchor/'+curr.keyID);
  a.equal(count,tree?(curr.kind==='bit'?128:248)*curr.g:128);
  a.equal(sender,tree?curr.H:curr.V);a.equal(entry.sender,sender);
  a.equal(entry.delta,delta);a(entry.at+count<=entry.m);
  const start=entry.at;entry.at+=count;stage=tree?2:0;
  const width=Math.ceil(count/8)+16;
  const q=Buffer.alloc(width*128),c=entry.choices?Buffer.alloc(width):null;
  entry.tags.copy(q,0,start*16,entry.at*16);entry.tags.fill(0,start*16,entry.at*16);
  if(c){entry.choices.copy(c,0,start/8,entry.at/8);entry.choices.fill(0,start/8,entry.at/8);}
  return cursor(q,c,count);
}
function finish(){
  a(stage===0&&idx===plan.length);for(const v of store.values())a.equal(v.at,v.m);
  store.clear();raw.length=0;
}
module.exports={prepare,begin,inner,key,take,finish};
