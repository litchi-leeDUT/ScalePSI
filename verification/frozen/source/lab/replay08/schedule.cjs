'use strict';
const assert=require('node:assert/strict');
const {layout,exchange}=require('../barrier07.cjs');
const {block}=require('../../v36/backend05.cjs');
const {manifest}=require('../../base/lab/inspect06.cjs');
const roles=['A','B'];
function tablePlan({capacity:c,D,mode}){
  assert(D===229&&[1,64,65].includes(c)&&['dense','batch1'].includes(mode));
  const legacy=mode==='dense',h=c+1,L=h*D;
  const frames=manifest(8).slice(0,4).map(({phase,tag,role,len})=>({phase,tag,role,len}));
  let phase='correlation',blocks;
  const add=(tag,role,len)=>frames.push({phase,tag,role,len});
  const both=(tag,len=32)=>roles.forEach(x=>add(tag,x,len));
  const bill={main:0,other:0,extra:0,calls:0,sync:64};
  const requests=[
    {name:'tree0',sender:'A',count:248*D},
    {name:'main/A',sender:'B',count:D+c*(legacy?58:D)+L+c+1},
    {name:'main/B',sender:'A',count:D+1+L}
  ];
  if(legacy){
    requests.push({name:'orbit',sender:'B',count:57*128*c});
    for(const {name,sender:V,count} of requests){
      const H=V==='A'?'B':'A',m=count*(name.startsWith('main/')?128:1);
      bill[name==='tree0'?'other':'main']+=32*m;
      for(let j=0;j*262144<m;j++){
        const k=Math.min(m-j*262144,262144),s='v2/8/'+name+'/'+j+'/';
        const t=s+'ext/'+V+'/';
        add(s+'base/'+V+'/S',H,4224);add(s+'base/'+V+'/R',V,4224);
        for(let l=0;l<4;l++)add(t+'U'+l,H,32*(16+k/8));
        add(t+'challenge',V,32);add(t+'proof',H,32);both(t+'accepted');
        add(s+'cot/'+name,V,16*k);
        bill.calls+=10624;
      }
    }
  }else{
    blocks=layout(requests,1);
    for(const b of blocks){
      const q=block(b.name,b.j,b.n,b.V,b.kind==='bit',2);
      for(const x of q.out.slice(0,-3))add(x.tag.replace('v2/5/','v2/7/'),x.role,x.len);
      bill[b.name==='tree0'?'other':'main']+=q.gen.total;
      bill.extra+=q.check.total;bill.calls+=q.calls.total;
    }
    frames.push(...exchange);bill.extra+=96;
  }
  both('ports');
  phase='preprocess';
  add('tree0/swap','B',15*D);
  add('tree0/path','A',D*(31*112+15*(c+2)));
  const t='old/g0/',coin=name=>{both(t+name+'/commit');both(t+name+'/open');};
  add(t+'b','B',D*16);add(t+'key','B',16);coin('project');
  add('g0/seal','A',32);coin('shift');add(t+'t0','B',16*L);
  add('g0/left','A',32+16*(D+c*(legacy?115:D)+c*(D-1)));
  add(t+'s','A',16*L);add(t+'inverse','A',16*c);coin('lambda');
  add(t+'z','A',16*D);both(t+'column/MAC.digest');both(t+'column/MAC.salt');
  add(t+'powers/rho','B',16);add(t+'powers/proof','A',32);
  both('prepared');
  return {bill,frames,blocks};
}
module.exports={tablePlan};
