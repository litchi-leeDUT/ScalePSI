'use strict';
const assert=require('node:assert/strict');
const {windows}=require('./filter09.cjs');
const {block}=require('../v36/backend05.cjs');
const {layout}=require('./narrow06.cjs');
const {exchange}=require('./barrier07.cjs');
const {size,limit}=require('./replay08/stage.cjs');
const {plan}=require('./offline06.cjs');
const widths={kept:16,wide:10,slab10:10,slab13:13};
function generatePlan(items,spaces,t,limits){
  const ws=windows(items,t,limits),frames=[],blocks=ws.flat(),pools={};
  const bill={main:0,other:0,extra:0,calls:0,sync:64};
  for(const [j,group] of ws.entries()){
    for(const b of group){
      const bit=b.kind==='bit',x=block(b.name,b.j,b.n,b.V,bit,b.g);
      const path=bit?16*(16-t)*b.g:0;
      const adjust=bit?(t-16)*b.g*(Math.ceil(b.n/8)+40):0;
      const gen=x.gen.total+path,extra=x.check.total+adjust;
      const p=pools[b.name]??={g:b.g,blocks:0,n:0,gen:0,extra:0,calls:0,frames:0,A:0,B:0};
      p.blocks++;p.n+=b.n;p.gen+=gen;p.extra+=extra;p.calls+=x.calls.total;
      bill[b.name.startsWith('main/')?'main':'other']+=gen;
      bill.extra+=extra;bill.calls+=x.calls.total;
      for(const y of x.out.slice(0,-3)){
        const tag=y.tag.replace('v2/5/','v2/9/').replace('b4/old/'+b.H+'/'+b.g+'/0/','b9/'+b.H+'/'+b.g+'/'+t+'/');
        const len=y.len+(tag.endsWith('/path')?path+adjust:0);
        frames.push({...y,tag,len});p[y.role]+=len;p.frames++;
      }
      assert.equal(p.A+p.B,p.gen+p.extra+p.calls);
    }
    frames.push(...exchange.map(f=>({...f,tag:'v2/9/w'+j+'/'+f.tag})));
    bill.extra+=96;
  }
  for(const x of spaces.flatMap(layout)){frames.push(x);bill.extra+=x.len;}
  for(const role of ['A','B'])frames.push({phase:'correlation',tag:'ports',role,len:32});
  return {frames,bill,blocks,ws,pools};
}
function small(p,old){
  const spec=p.capacity?{items:old.blocks.map(({name,count,V})=>({name,count,sender:V})),spaces:[]}:plan(8);
  const x=generatePlan(spec.items,spec.spaces,widths[p.mode],p.mode.startsWith('slab')?{single:262144}:undefined);
  x.frames=old.frames.slice(0,4).concat(x.frames,old.frames.filter(f=>!['setup','correlation'].includes(f.phase)));
  return x;
}
function stats(ws,r,failed=-1,cap=limit){
  const sizes=ws.map(w=>w.reduce((s,b)=>s+size(b,r),0));
  const planned=sizes.reduce((x,y)=>x+y,0),stored=ws.flat().length;
  return {cap,planned,peak:Math.max(...sizes),live:0,stored,replayed:stored-(ws[failed]?.length??0),
    wiped:planned,windows:ws.length};
}
module.exports={generatePlan,small,stats,widths};
