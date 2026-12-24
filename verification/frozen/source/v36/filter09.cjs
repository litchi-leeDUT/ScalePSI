'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const {after,generation}=require('./wire09.cjs');
const {generatePlan,stats}=require('../lab/plan09.cjs');
const {depths}=require('../lab/bits04.cjs');
const {audit,threshold}=require('../base/lab/budget10.cjs');
const {shape,rows,target}=require('./budget08.json');
const prior=require('./budget07.json').rows.find(r=>r.name==='batch1');
const original=require('./budget06.json').cases.find(x=>x.name==='joint1');
const sum=(xs,f)=>xs.reduce((s,x)=>s+f(x),0);
const up=(x,y)=>(x+y-1n)/y;
const roles=['A','B'];
function demand(){
  const n=65536,N=66048,K=1024,D=229,L=D*(N+K),C=K*D,R=33*n/32;
  const gates=251*N/32,P=gates+R,J=9*N/512,m=2*gates+R;
  assert.deepEqual([n,N,K,D,L,C,R,P],[shape.n,shape.N,shape.K,shape.D,shape.L,shape.C,shape.R,shape.P]);
  const hA=N+2+7*N/32+66,hB=n+2+(3*n+K+2*n)/32+33;
  const oldA=4*m+P+J+33+1+32*(n+1)+hA+n+N+P+3*128;
  const oldB=3*m+gates+J+1+hB+2*n+P+3*128;
  const bits=h=>193*N+32*P+n+18*h;
  const items=[
    ['main/A','B',2*L+N+K],['main/B','A',C+1+L],
    ['old/A/field','B',oldA],['old/beta','B',2*m],['old/B/field','A',oldB],['old/alpha','A',m],
    ['new/A/field','B',6*n+2],['new/beta','B',2*n],['new/B/field','A',3*n+1],['new/alpha','A',n],
    ['old/A/bit','B',bits(N)+33*n+N],['old/B/bit','A',bits(n)],['old/rot','A',248*m],
    ['new/A/bit','B',n],['new/B/bit','A',n],['new/rot','A',248*n]
  ].map(([name,sender,count])=>({name,sender,count}));
  assert.deepEqual(items,original.requests);
  for(let j=0;j<K;j++)items.push({name:'tree'+j,count:248*D,sender:'A'});
  const spaces=roles.flatMap(H=>[['input',n],['upper',H==='A'?N:n],['kernel',P]]
    .map(([kind,n])=>({id:'old',H,kind,n})));
  assert.deepEqual(spaces,original.spaces);
  return {items,spaces};
}
// Integer bound for the ideal, filtered comparison. No computational losses included.
function error(plan){
  const G=1n<<40n,q=1n<<128n,den=1n<<512n;
  const common=(3n*G+4n)*(den/q)+(4n*G+4n)*(den>>256n);
  const counts={},terms={};
  let nodes=0n,leaves=0n;
  const count=(k,x)=>{counts[k]=(counts[k]||0)+1;terms[k]=(terms[k]??0n)+x;};
  for(const b of plan.blocks){
    const {g,t,kind}=b,field=kind==='field';
    const widths=field?Array(31).fill(8):depths(t);
    let J=1n;
    for(const d of widths){
      const z=1n<<BigInt(d);
      nodes+=2n*BigInt(g)*z*(2n*z-2n);
      leaves+=BigInt(g)*z;
      J+=BigInt(d*g)*z*(z-1n)/2n;
    }
    const fold=field?(31n*BigInt(g)*32640n)**17n:J*J*(den>>192n);
    const pass=g===1?den/q:(den>>256n)+(den>>65n);
    count((b.rot?'rot':kind)+g,fold+pass+common+(b.rot?G*(den/q):0n));
  }
  const C=22253563n,hit=5n*G,H35=22332055681n;
  const positions=BigInt(sum(plan.blocks,x=>x.rot?x.n:0));
  assert.equal(positions,289973504n);
  const windows=BigInt(plan.ws.length),blocks=BigInt(plan.blocks.length);
  const B=H35+6n*G+nodes+4n*positions+64n*(blocks+windows+6n+1n);
  terms.windows=(blocks+windows)*8n*(G+2n)**2n*(den>>256n);
  terms.narrow=6n*(2n*(den/q)+(G+1n)*(den>>256n));
  const local=Object.values(terms).reduce((a,b)=>a+b);
  const S=10n**116n<<4160n;
  const parts={loadA:2577n*(S/10n**116n),loadB:3201n*(S/10n**16n),projection:0n,
    weightedMain:S>>65n,weightedAux:2n*(S>>65n),mixed:S>>4160n,
    algebra:C*(S/q),hit:hit*(S/q),oracle:8n*B*B*(S>>256n),generator:local*(S/den)};
  const total=Object.values(parts).reduce((a,b)=>a+b);
  assert(total<(S>>40n));
  return {counts,terms,denPower:512,local,G,C,hit,H35,nodes,leaves,B,
    ceil1e32:Object.fromEntries(Object.entries(parts).map(([k,v])=>[k,up(v*10n**32n,S)])),
    totalCeil1e32:up(total*10n**32n,S)};
}
function quote(t,tail,detail=true){
  const {items,spaces}=demand(),plan=generatePlan(items,spaces,t),{bill,blocks,ws}=plan;
  const {main,other,extra,calls}=bill;
  const gen=main+other+extra,conversion=tail.conversion.payload.total,online=tail.online.payload.total;
  const reserve=65536,cold=gen+conversion+online+reserve;
  const wire=generation(plan),setup=276;
  const framed=wire.wire+setup+conversion+online+reserve;
  const fixed=framed+tail.conversion.extra,layoutBytes=fixed-tail.unusedReserve;
  assert.equal(fixed,cold+calls+wire.headers+setup+64+tail.conversion.extra);
  const sides=Object.fromEntries(roles.map(r=>[r,wire[r]+138+tail.conversion.wire[r]+tail.online.wire[r]]));
  assert.equal(layoutBytes,sides.A+sides.B);
  const frames=wire.frames+4+tail.conversion.frames+tail.online.frames;
  const groups={};
  for(const [name,p] of Object.entries(plan.pools)){
    const key=name.startsWith('tree')?'tree':name;
    const dst=groups[key]??={};
    for(const [k,x] of Object.entries(p))dst[k]=k==='g'?x:(dst[k]||0)+x;
  }
  const mainCheck=groups['main/A'].extra+groups['main/B'].extra;
  assert.equal(gen,sum(Object.values(groups),p=>p.gen+p.extra)+ws.length*96+wire.lines.restricted.total);
  const err=error(plan);
  const stage=Object.fromEntries(roles.map(r=>[r,stats(ws,r)]));
  const row={t,depths:depths(t),main,other,extra,mainCheck,gen,conversion,online,reserve,cold,
    calls,generationWire:wire.wire,framed,fixed,layoutBytes,frames,room:target-fixed,
    baselineMin:threshold(fixed,'at110'),ceiling1e32:err.totalCeil1e32};
  if(detail)Object.assign(row,{setup,sides,windows:ws.length,blocks:blocks.length,stage,
    keyIDs:new Set(blocks.map(b=>b.keyID)).size,groups,wire,error:err,
    priceTests:{extra32EachFrame:fixed+32*frames,maxExtraPerFrame:Math.floor((target-fixed)/frames),
      maxExtraPerExtension:Math.floor((target-fixed)/wire.calls)}});
  return row;
}
function build(){
  const old=after(true),tail=after(),v=audit().find(x=>x.mode==='full');
  const main=v.byUse.main.bytes,gen=v.bytes,base=v.scenarios[1];
  const dense={main,other:gen-main,gen,conversion:old.conversion.payload.total,
    online:old.online.payload.total,reserve:65536,cold:base.cold,withCalls:base.freshCallsCold};
  assert.equal(dense.cold,gen+dense.conversion+dense.online+65536);
  assert.equal(dense.cold,254303278080);
  assert.deepEqual(tail.conversion.payload,prior.conversion);
  assert.deepEqual(tail.online.payload,prior.online);
  const short=rows.find(x=>x.name==='batch1'),first={...short,gen:short.main+short.other+short.adjust,
    fixed:short.framed+tail.conversion.extra,layoutBytes:short.framed+tail.conversion.extra-tail.unusedReserve};
  const kept=quote(16,tail),wide=quote(10,tail);
  const sensitivity=[15,14,13,12,11].map(t=>quote(t,tail,false));
  const data={scope:'Full mode. Conditional fixed application records. No deployment upper bound.',
    shape,target,dense,old,first,tail,kept,wide,sensitivity,
    unknown:['joint malicious issuance and consistency overhead','authentication, provisioning, retries and transport',
      'private banks, physical time and memory','real hash and full byte-level refinement']};
  return JSON.parse(JSON.stringify(data,(_,v)=>typeof v==='bigint'?String(v):v));
}
module.exports={build,quote,error,demand};
if(require.main===module){
  const opt=process.argv[2],file=path.join(__dirname,'budget09.json'),data=build();
  assert([undefined,'--write','--check'].includes(opt));
  if(opt==='--write')fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n',{flag:'wx'});
  if(opt==='--check')assert.deepEqual(JSON.parse(fs.readFileSync(file,'utf8')),data);
  console.table([data.kept,...data.sensitivity,data.wide].map(({t,gen,cold,fixed,room})=>({t,gen,cold,fixed,room})));
}
