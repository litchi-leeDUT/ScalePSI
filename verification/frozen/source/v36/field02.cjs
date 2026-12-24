'use strict';
// Full-mode payload scenarios. Calls and extra alignment work are separate
// from useful rows. No quotes for an unimplemented field-native generator.
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const prior=require('./ledger.cjs');
const roles=['A','B'],peer=r=>r==='A'?'B':'A';
const sum=(xs,f=x=>x)=>xs.reduce((a,x)=>a+f(x),0);
const total=(A=0,B=0)=>({A,B,total:A+B});
const combine=(...xs)=>total(...roles.map(p=>sum(xs,x=>x[p])));
const bump=(x,p,b)=>{x[p]+=b;x.total+=b;};
const width=128,cap=900000,line=16*width;
function pools(rows,single){
  const out=[];
  for(const d of ['old','new'])for(const H of roles)for(const long of [false,true]){
    const V=peer(H),scalar=long?(V==='A'?'alpha':'beta'):(d==='old'?'k':'omega')+V;
    const v=rows.filter(r=>r.kind==='NL'&&r.holder===H&&r.domain===d&&(r.group==='longVOLE')===long);
    for(const r of v){
      assert.equal(r.sender,V);
      assert.equal(r.delta,long?'random '+d+' '+scalar:'fixed '+scalar);
    }
    const count=r=>single&&r.use==='keyShare'?1:r.count;
    const main=sum(v.filter(r=>r.group==='main'),count),useful=sum(v,count);
    const before=sum(v,r=>r.internal),denseFallback=line*useful;
    out.push({domain:d,scalar,H,V,long,main,other:useful-main,useful,before,denseFallback,
      directCalls:Math.ceil(useful/Math.floor(cap/width)),
      checkedCalls:Math.ceil(useful/(Math.floor(cap/width)-Number(!long))),
      nativeBperLine:null});
  }
  return out;
}
function scenario({summary:s,rows},single,checked){
  const classes=pools(rows,single),main=total(),other=total(),adjust=total(),overhead=total();
  const narrow={},base=s.scenarios.internal;
  const pieces=[];
  function append(name,V,coords,calls){
    const H=peer(V),padding=(8-coords%8)%8;
    bump(overhead,V,4288*calls);bump(overhead,H,6336*calls+16*padding);
    pieces.push({name,V,coords,calls,padding});
  }
  const rest=(name,V,coords)=>{
    const k=name+'/'+V;
    narrow[k]=(narrow[k]||0)+coords;
  };
  for(const r of rows.filter(r=>r.coords&&r.kind!=='NL')){
    const group=r.group==='main'?main:other;
    for(const p of roles)bump(group,p,r['internal'+p]);
    rest(r.domain==='old'&&r.kind==='NB'?'bits':'rot',r.sender,r.coords);
  }
  const nonField={main:main.total,other:other.total,total:main.total+other.total};
  let links=0,anchors=0,sacrifices=0;
  for(const g of classes){
    bump(main,g.H,g.main*line);bump(other,g.H,g.other*line);
    const c=checked?g.checkedCalls:g.directCalls;
    const align=checked&&!g.long?c:0;
    append(g.domain+'/'+g.scalar,g.V,width*(g.useful+align),c);
    if(align){
      const old=g.domain==='old';
      rest(old?'bits':'rot',g.V,width*align);
      // H: matrix for one sacrificial row, one anchor, d and digest.
      // V: optional ROT correction for output anchor, e and answer.
      bump(adjust,g.H,align*(2*line+48));
      bump(adjust,g.V,align*((old?0:line)+32));
      links+=align;anchors+=align*(old?line:2*line);sacrifices+=align*line;
    }
  }
  for(const [k,coords] of Object.entries(narrow))append(k,k.at(-1),coords,Math.ceil(coords/cap));
  const conversion=total(base.conversion.A,base.conversion.B-16*(single?s.shape.K-1:0));
  const online=total(base.online.A,base.online.B);
  const body=combine(main,other,adjust,conversion,online),cold=body.total+base.reserve;
  const calls=sum(pieces,x=>x.calls);
  assert.equal(overhead.total,calls*s.oncePerCall.total);
  assert.equal(adjust.total,anchors+sacrifices+80*links);
  assert.equal(main.total+other.total,nonField.total+sum(classes,g=>g.denseFallback));
  return {single,checked,main,other,nonField,align:{links,anchors,sacrifices,e:16*links,
    d:16*links,digests:32*links,answers:16*links},adjust,conversion,online,
    reserve:base.reserve,body,cold,delta01:base.cold-cold,delta35:s.scenarios.dense.cold-cold,
    pieces,calls,overhead,withCalls:cold+overhead.total};
}
// Natural-unit thresholds, keeping the remaining consumers at round 11
// prices. Exclusive ceilings are necessary, not joint or attainable quotes.
function prices(rows,s,direct){
  const target=s.planning.target,old=s.scenarios.internal;
  const field=rows.filter(r=>r.kind==='NL');
  const groups={
    ST:r=>r.group==='main'&&['s','t0'].includes(r.use),
    mainF:r=>r.group==='main',internalW:r=>r.domain==='old'&&r.group!=='longVOLE',
    outputW:r=>r.domain==='new'&&r.group!=='longVOLE',long:r=>r.group==='longVOLE',
    allW:r=>r.group!=='longVOLE',allF:()=>true
  };
  const out=[];
  for(const single of [false,true])for(const [scope,test] of Object.entries(groups)){
    const v=field.filter(test);
    if(single&&!v.some(r=>r.use==='keyShare'))continue;
    const saved=single?s.shape.K-1:0,removed=sum(v,r=>r.internal);
    const units=sum(v,r=>r.count)-saved,budget=s.planning.budget+16*saved;
    const fixed=old.generation.total-removed;
    const margin=budget-fixed;
    const row={scope,single,units,unknown:'p',removed,fixed,budget,
      equal01BperLine:(removed+16*saved)/units,
      exclusiveBperLine:budget/units,margin,feasibleWithRest01:margin>=0};
    if(scope==='allF'&&single)assert.equal(fixed,direct.nonField.total);
    out.push(row);
  }
  return out;
}
function build(){
  const prev=prior.build();prior.verify(prev);
  const {rows,summary:s}=prev;
  const direct=scenario(prev,true,false),checked=scenario(prev,true,true);
  const keep=scenario(prev,false,false);
  const list=pools(rows,true);
  const stock=pools(rows,false);
  // Independent main-loop and auxiliary counts from Columns/Bene/Auxiliary.
  const {D,N,K,P,J,n}=s.shape,C=K*D,L=(N+K)*D;
  let singleton=0;
  for(let j=1;j<=D;j+=2)if(2*j>D)singleton++;
  assert.deepEqual(stock.map(x=>x.main),[C+N*singleton+L+N+K,0,C+K+L,0,0,0,0,0]);
  assert.deepEqual(stock.map(x=>x.useful),[27007152,4*P,19771582,2*P,
    10*n+2,4*n,7*n+2,2*n]);
  const boundaries=sum(rows.filter(r=>r.group==='boundaries'),r=>r.count);
  assert.equal(boundaries,(7*N+5*n)/32+Math.ceil(K/32));
  const masks=sum(rows.filter(r=>r.kind==='NL'&&r.action.includes('mask')&&r.domain==='old'),r=>r.count);
  assert.equal(masks,K+2*J+33+3*33);
  assert.equal(sum(stock,x=>x.useful),s.units.NL);
  assert.equal(keep.main.total,s.scenarios.internal.main.total);
  assert.equal(keep.cold-direct.cold,(line+16)*(K-1));
  assert.equal(checked.cold-direct.cold,checked.adjust.total);
  const limits=prices(rows,s,direct);
  const useful=sum(list,g=>g.useful);
  const budget=s.planning.budget+16*(K-1);
  const rawW=sum(list.filter(g=>!g.long),g=>g.useful)+checked.align.links;
  const summary={scope:'v32 full layout, conditional payload in B, no full run',shape:s.shape,
    v35:s.scenarios.dense.cold,round01:s.scenarios.internal.cold,
    stock,perBucket:keep,shared:direct,sharedChecked:checked,
    useful,boundaries,masks,budget,target:s.planning.target,
    checkedPrice:{rawW,unknownBperLine:null,
      equalDirectWithDenseAnchors:line-checked.adjust.total/rawW,
      equalDirectWithCalls:line-(checked.withCalls-direct.withCalls)/rawW,
      long:sum(list.filter(g=>g.long),g=>g.useful),
      anchors:checked.align.links,public:80*checked.align.links,
      exclusiveIfSamePrice:(budget-80*checked.align.links)/(useful+2*checked.align.links)},
    unknown:['field-native generator per pool','joint active security and designated key enforcement',
      'setup beyond modeled calls, transport, chunk scheduling, framing and extra checks']};
  return {summary,list,limits};
}
function csv(xs){
  const keys=Object.keys(xs[0]);
  return [keys,...xs.map(x=>keys.map(k=>x[k]??'unknown'))].map(row=>row.join(',')).join('\n')+'\n';
}
module.exports={build,pools,scenario};
if(require.main===module){
  const {summary:s,list,limits}=build(),arg=process.argv[2];
  assert([undefined,'--check','--write'].includes(arg));
  if(arg)for(const [name,body] of Object.entries({'budget02.json':JSON.stringify(s,null,2)+'\n',
      'pools02.csv':csv(list),'prices02.csv':csv(limits)})){
    const file=path.join(__dirname,name);
    if(arg==='--write')fs.writeFileSync(file,body);
    else assert.equal(fs.readFileSync(file,'utf8').replaceAll('\r\n','\n'),body);
  }
  console.log(JSON.stringify({verified:arg==='--check',v35:s.v35,round01:s.round01,perBucket:s.perBucket.cold,
    shared:s.shared.cold,checked:s.sharedChecked.cold,useful:s.useful,budget:s.budget}));
}
