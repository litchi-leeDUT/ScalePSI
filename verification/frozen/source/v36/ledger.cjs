'use strict';
// Round 11, full field. Demand from loop bounds, never inferred from prices,
// frame lengths or archived totals. Archived JSON is used only by verify().
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const n = 65536, K = n/64, extra = 512, D = 229, reserve = 65536;
const roles = ['A','B'], peer = r => r==='A'?'B':'A';
const sum = xs => xs.reduce((a,b)=>a+b,0);
const total = (rows,k) => sum(rows.map(x=>x[k]));
const positive = x => assert(Number.isSafeInteger(x) && x>0);
const pick = (r,p,x) => p===r ? x : 0;
const target = (4074+129)*1100000;

function shape(){
  const caps = Array.from({length:K},(_,i)=>64+Math.floor(extra/K)+Number(i<extra%K));
  const N = sum(caps), L = sum(caps.map(c=>(c+1)*D)), columns = K*D;
  let chains=0,singles=0,powers=0;
  for(let j=1;j<=D;j+=2){
    if(j*2<=D) chains++; else singles++;
    for(let k=j;k<=D;k*=2) powers++;
  }
  assert.equal(powers,D);
  const depth=2*Math.log2(2*n)-1, W=depth*n;
  const layers=[43,14,5,2,1], tri=[42,14,5,1,0];
  let width=128, products=0, calls=0;
  for(const [i,g] of layers.entries()){
    const carry=width-2*g-tri[i];
    assert([0,1].includes(carry));
    width=g+carry;
    for(const m of [g+2*tri[i],tri[i]]) if(m){
      positive(512*m/32);
      products+=N*m;
      calls+=N/512;
    }
  }
  assert.equal(width,1);
  const P=(products+W)/32, J=calls+depth;
  return {n,N,K,D,L,columns,chains,singles,layers,depth,W,products,P,J,F:P+n};
}

// NC/NR/NB count single choices, NL counts field elements. A/B in the
// last columns denote actual sends. A map is a view, never a fresh pad.
function consumers(s){
  const {N,L,columns:c,chains,singles,layers,depth,W,P,J}=s;
  const rows=[];
  function add(source,group,use,domain,holder,kind,count,delta,choice,action){
    positive(count);
    const sender=holder==='both'?'-':peer(holder);
    const q=count*({NC:1,NR:1,NB:1,NL:128,map:0}[kind]);
    const U=16*q, adjust=kind==='NR'?0:U;
    const main=group==='main', eligible=domain==='old' && delta==='fixed k'+sender;
    const sent=r=>pick(r,holder,U)+pick(r,sender,adjust);
    rows.push({source,group,use,domain,holder,sender,kind,count,delta,choice,action,
      coords:q,matrix:U,adjust,oldA:sent('A'),oldB:sent('B'),dense:U+adjust,
      mainOnly:main?U:U+adjust,internalA:eligible?pick('A',holder,U):sent('A'),
      internalB:eligible?pick('B',holder,U):sent('B'),internal:eligible?U:U+adjust});
  }
  function w(source,group,use,owner,count,kind='NL',action='bind',id='old'){
    add(source,group,use,id,owner,kind,count,'fixed '+(id==='old'?'k':'omega')+peer(owner),
      kind==='NL'?'random F':'random bit',action);
  }
  const map=(src,use,count,from,owner='both')=>
    add(src,'linear',use,'derived',owner,'map',count,'inherited','linear',from);
  add('Tree.RawTrees','tree','paths','tree','B','NC',31*8*c,'random per bucket','random bit','swap + puncture');
  const col=(name,p,t,k='NL',how='bind')=>w('Columns','main',name,p,t,k,how);
  col('b','B',c);
  col('keyShare','B',K);
  col('guardA','A',c,'NL','sealed offset');
  col('chain bits','A',128*N*chains,'NB','ExpandBits + sealed offset');
  col('singletons','A',N*singles,'NL','sealed offset');
  col('t0','B',L);
  col('s','A',L);
  col('inverse','A',N);
  col('powers.mask','A',K,'NL','private mask');
  map('Columns.ExpandBits','powers from chain bits',N*(D-singles),'same 128 bits per chain','A');
  map('Columns.FinishMain','data A',N*D,'powers + public correction','A');
  map('Columns.FinishMain','shifted B',c,'b + U keyShare','B');
  map('Columns.FinishMain','C',N*D,'s + t0 + public multiples of keyShare and B');
  for(const [id,h,batches] of [['old',P,J],['new',n,1]]){
    const m=2*h;
    add('Tensor.RawTwo','shortROT','pairs',id,'B','NR',744*m,'none: independent branches','random bit','low two bits + code');
    for(const [p,t,d] of [['B',m,'alpha'],['A',2*m,'beta']]){
      add('Auxiliary.Supply','longVOLE',d,id,p,'NL',t,'random '+id+' '+d,'random F','blind + shift');
    }
    for(const [tag,p,t] of [['a','A',2*m],['s','A',2*m],['t','B',2*m],['b','B',m]])
      w('Auxiliary.Supply','supply',tag,p,t,'NL','bind',id);
    for(const p of roles){
      w('Auxiliary.Multiply','local','local product',p,h,'NL','bind',id);
      w('Auxiliary.LocalMulCheck','local','mul.mask',p,batches,'NL','private mask',id);
      w('Bene.MakeOutputs','copy','mask bit',p,n,'NB',id==='old'?'random pad':'rebind',id);
      w('Bene.MakeOutputs','copy','hide',p,1,'NL',id==='old'?'random pad':'rebind',id);
    }
  }
  w('Bene.MakeOutputs','copy','exportQ','A',n,'NL','full-width rebind','new');
  w('Bene.MakeRouting','route','controls','A',W,'NB','bit bind');
  w('Bene.MakeRouting','route','indices','A',W);
  w('Bene.MakeRouting','route','indices.mask','A',depth,'NL','private mask');
  map('Bene.MakeRouting','sigma',2*n,'same controls and bound products','A');
  for(const p of roles){
    const h=p==='A'?N:n;
    for(const [use,bits] of [['decoded',32],['kernel',96]])
      w('Pack32.BitProducts','decode',use,p,bits*P,'NB','fresh lift coordinate');
    w('Gates.MakeGates','gates','entry',p,128*N,'NB','fresh mask');
    layers.forEach((g,i)=>w('Gates.MakeGates','gates','gate'+(i+1),p,g*N,'NB','fresh mask'));
    w(p==='A'?'Bene.MakeOutputs':'Local.Bind','input',p==='A'?'qStart':'inputB',p,127*n,'NB','127-bit subspace');
    w('Local.HashBind','hash','hash bits',p,128*h,'NB','one shared source');
    map('Local.HashBind','hash and two candidates',3*h,'full + low 9 + next 9 with constant',p);
    w('Buckets.Prepare','witness','weights',p,h);
    w('Buckets.Quotient','witness','quotient',p,2);
    for(const use of ['den','sum','weighted']) w('Local.HashProof','boundaries',use,p,h/32);
  }
  for(const [use,p,h] of [['routing.left','A',N],['routing.right','A',N],['roots.left','B',K],
    ['roots.right','B',2*n],['returnCheck.left','A',N],['returnCheck.right','A',N]])
    w('Local.Chain','boundaries',use,p,Math.ceil(h/32));
  for(const [name,p] of [['Alice','A'],['Bob','B'],['Return','A']])
    w('Local.Prove','responses',name,p,33,'NL','private masks');
  w('Shared.Finish','flag','flag','A',N,'NB','bit bind');
  map('Pack32.BitProducts','decode mask',P,'32 lifted outputs + 96 kernel bits per side');
  map('Gates.MakeGates','entryMask',N,'entry bits');
  map('Buckets.Prepare','Alice input pad',n,'reuse qStart once for input','A');
  map('Buckets.Prepare','slot',N,'first power times public ratio','A');
  map('Buckets.Prepare','coeff',c,'shifted B + public offset','B');
  map('Shared.Entry','evaluation',N,'C and powers with public coefficients and ratios');
  map('Shared.Finish','answer',n,'new product and copies with public differences + refresh');
  return rows;
}

// Each message group counts bytes on the v32 payload interface, before
// headers. Per-call overheads for the generator belong in a separate layer.
function wire(s){
  const {N,L,columns:c,chains,singles,layers,depth,W,P,J,F}=s;
  const rows=[];
  function send(stage,tag,role,bytes){
    positive(bytes);
    rows.push({stage,tag,role,bytes});
  }
  const both=(stage,tag,x)=>roles.forEach(p=>send(stage,tag,p,x));
  function coin(stage,name,t=1){
    both(stage,name+'commit',32*t);
    both(stage,name+(name?'open':'reveal'),32*t);
  }
  function seal(stage,t){
    both(stage,'MAC.digest',32*t);
    both(stage,'MAC.salt',32*t);
  }
  function prove(stage,name,p,t,small=false){
    send(stage,name+(small?'.rho':'.fold'),peer(p),16*t);
    send(stage,name+'.response',p,16*t*(stage==='online'?34:2));
  }
  const main=(tag,p,x)=>send('main',tag,p,x);
  send('tree','swap','B',15*c);
  send('tree','paths','A',31*7*16*c);
  send('tree','row correction','A',15*(L+c));
  send('two','choice','B',77*2*F);
  send('two','adjust','A',154*2*F);
  main('b','B',16*c);main('keyShare','B',16*K);
  coin('main','left.',K);main('leftSeal','A',32*K);
  coin('main','right.',K);main('t0','B',16*L);
  main('leftSalt','A',32*K);
  main('guardA','A',16*c);main('representatives','A',16*N*(chains+singles));
  main('correction','A',16*N*(D-1));main('s','A',16*L);
  main('inverse','A',16*N);coin('main','raw.',K);
  main('maskedFold','A',16*c);seal('main',K);prove('main','powers','A',K);
  const aux=(tag,p,x)=>send('aux',tag,p,x);
  const m=2*F;
  aux('blindB','B',16*m);aux('blindA','A',32*m);
  for(const tag of ['shiftA.','shiftB.','mulcoin.']) coin('aux',tag,2);
  aux('mula','A',32*m);aux('muls','A',32*m);
  aux('mult','B',32*m);aux('mulb','B',16*m);aux('multopen','A',16*m);
  both('aux','mullocal',16*F);
  for(const p of roles) prove('aux','mul',p,J+1,true);
  aux('muldx','A',16*m);aux('muldy','B',16*m);
  both('aux','decode',16*P);
  aux('controls','A',W/8);aux('indices','A',16*W);prove('aux','indices','A',depth,true);
  aux('exportQ','A',16*n);both('aux','exportBit',n/8);both('aux','exportHide',16);
  coin('aux','export.');both('aux','exportOpen',16);
  seal('aux',2+(J+1)+J+2); // two raw, all diff, packed decode, both copies
  const online=(tag,p,x)=>send('online',tag,p,x);
  both('online','input',16*n);coin('online','');
  online('tau','A',17*N/8);online('ratio','A',16*N);
  for(const [p,h] of [['A',N],['B',n]]){
    for(const tag of ['hash','weights']) online(tag,p,16*h);
    online('quotient',p,32);
    for(const tag of ['den','sum','weighted']) online(tag,p,16*h/32);
  }
  online('coeff','B',16*c);both('online','alpha',48);
  for(const proof of ['routing','returnCheck']) for(const side of ['left','right'])
    online(proof+'.'+side,'A',16*N/32);
  online('roots.left','B',16*Math.ceil(K/32));online('roots.right','B',16*2*n/32);
  for(const [name,p] of [['Alice','A'],['Bob','B'],['Return','A']]) prove('online',name,p,1);
  both('online','entry',16*N);
  layers.forEach((g,i)=>both('online','gate'+(i+1),g*N/8));
  seal('online',2+layers.length);
  online('flag','A',N/8);online('returnPoint','B',32);
  both('online','last',n/8);coin('online','refresh.');
  return rows;
}

function partition(rows,key){
  const groups={};
  for(const r of rows) (groups[key(r)]??=[]).push(r);
  return groups;
}
function by(rows,key,fn){
  return Object.fromEntries(Object.entries(partition(rows,key)).map(([k,v])=>[k,fn(v)]));
}
function tally(v){
  const A=total(v.filter(r=>r.role==='A'),'bytes'),B=total(v,'bytes')-A;
  return {A,B,total:A+B};
}
const selected=(r,mode)=>mode==='mainOnly'?r.group==='main':
  mode==='internal' && r.domain==='old' && r.delta==='fixed k'+r.sender;
function chunkPlan(rows,mode){
  // Per extended sender, the dedicated chosen-key pool must be separate.
  // Full chunks are 8-aligned. One S/R pair and one check per call.
  const groups=by(rows.filter(r=>r.coords),r=>r.sender+(selected(r,mode)?'/fixed':'/rot'),v=>{
    const coords=total(v,'coords'),calls=Math.ceil(coords/900000);
    const padding=16*((8-coords%8)%8);
    const senderExtra=calls*(128*33+32+32);
    const holderExtra=senderExtra+calls*128*16+padding;
    const A=v[0].sender==='A'?senderExtra:holderExtra;
    return {coords,calls,padding,A,B:senderExtra+holderExtra-A,extra:senderExtra+holderExtra};
  });
  const v=Object.values(groups);
  return {groups,calls:total(v,'calls'),A:total(v,'A'),B:total(v,'B'),extra:total(v,'extra')};
}

function scenario(rows,frames,mode){
  const wireRows=frames.filter(r=>r.stage!=='online'),pre=tally(wireRows);
  const online=tally(frames.filter(r=>r.stage==='online'));
  const main=rows.filter(r=>r.group==='main'),other=rows.filter(r=>r.group!=='main');
  function cost(v){
    const matrix=total(v,'matrix'),adjust=total(v.filter(r=>!selected(r,mode)),'adjust');
    const A=total(v.filter(r=>r.holder==='A'),'matrix')+
      total(v.filter(r=>r.sender==='A'&&!selected(r,mode)),'adjust');
    return {matrix,adjust,A,B:matrix+adjust-A,total:matrix+adjust};
  }
  const generation=cost(rows),chunks=chunkPlan(rows,mode);
  assert.equal(total(rows,mode),generation.total);
  const A=generation.A+pre.A+online.A,B=generation.B+pre.B+online.B;
  const cold=A+B+reserve;
  return {main:cost(main),other:cost(other),generation,
    extraAdjustment:{newPayload:0,scope:'no additional adjustment in algorithm only'},
    conversion:pre,online,A,B,bodyTotal:A+B,reserve,cold,overTarget:cold-target,
    perInputB:cold/n,chunks,withChunkPayload:cold+chunks.extra};
}

// All divisions are for display. The numerator and denominator are preserved.
function prices(rows,budget){
  const fresh=rows.filter(r=>r.coords);
  const agg=by(fresh,r=>r.kind,v=>v);
  const family=by(fresh,r=>r.group+'/'+r.kind,v=>v);
  const all=total(rows,'dense'),units=total(rows,'coords');
  const keyed=by(fresh.filter(r=>r.delta.startsWith('fixed')),r=>r.domain+'/W/'+r.kind,v=>v);
  const groups={...agg,...family,...keyed,'all/coordinate':fresh};
  return Object.entries(groups).map(([name,v])=>{
    const count=name==='all/coordinate'?units:total(v,'count');
    const coords=total(v,'coords'),dense=total(v,'dense'),internal=total(v,'internal');
    const residual=budget-(all-dense);
    return {name,count,coords,dense,internal,denseBperItem:dense/count,
      internalBperItem:internal/count,exclusiveBudget:budget,exclusiveBperItem:budget/count,
      exclusiveBitsPerItem:8*budget/count,otherDenseRemaining:residual,
      otherDenseBperItem:residual<0?'infeasible':residual/count,
      proportionalBperItem:budget/units*(coords/count)};
  });
}

// Each row gets a proportional share of each side's per-call payload,
// including tail columns and byte alignment. Display only. The exact ratio
// is the indicated pool extra divided by its usable coordinates.
function amortized(rows,scenarios,budget){
  return rows.filter(r=>r.coords).map(r=>{
    const x={group:r.group,use:r.use,domain:r.domain,holder:r.holder,count:r.count,
      coords:r.coords,exclusiveBperItem:budget/r.count};
    for(const [mode,plan] of Object.entries(scenarios)){
      const pool=r.sender+(selected(r,mode)?'/fixed':'/rot');
      const g=plan.chunks.groups[pool];
      x[mode+'Pool']=pool;
      x[mode+'PayloadBperItem']=r[mode]/r.count;
      for(const p of roles){
        const usable=pick(p,r.holder,r.matrix)+pick(p,r.sender,selected(r,mode)?0:r.adjust);
        x[mode+p+'WithCallsBperItem']=usable/r.count+g[p]/g.coords*(r.coords/r.count);
      }
    }
    return x;
  });
}

function build(){
  const s=shape(),rows=consumers(s),frames=wire(s);
  const stages=by(frames,r=>r.stage,tally);
  const scenarios=Object.fromEntries(['dense','mainOnly','internal'].map(k=>[k,scenario(rows,frames,k)]));
  const {conversion,online,chunks}=scenarios.dense;
  const budget=target-conversion.total-online.total-reserve;
  const units=by(rows.filter(r=>r.coords),r=>r.kind,v=>total(v,'count'));
  const summary={scope:'full v32 topology, conditional payload, no measured main run',shape:s,units,
    coordinates:by(rows.filter(r=>r.coords),r=>r.sender,v=>total(v,'coords')),stages,
    byUse:by(rows.filter(r=>r.coords),r=>r.group,v=>({
      coords:total(v,'coords'),matrix:total(v,'matrix'),adjust:total(v,'adjust'),
      oldA:total(v,'oldA'),oldB:total(v,'oldB'),dense:total(v,'dense'),
      internalA:total(v,'internalA'),internalB:total(v,'internalB'),internal:total(v,'internal')})),
    scenarios,planning:{target,budget,budgetWithoutReserve:budget+reserve,
      budgetAfterDenseCalls:budget-chunks.extra,budgetAfterInternalCalls:budget-scenarios.internal.chunks.extra,
      uniformBperCoordinate:budget/total(rows,'coords'),uniformBitsPerCoordinate:8*budget/total(rows,'coords')},
    oncePerCall:{baseEach:128*33,tailHolder:128*16,challengeSender:32,proofHolder:32,
      confirmationEach:32,total:10624,cap:900000},
    oneSessionIllustration:{scope:'MemoryChannel framing, separate from main payload',
      setupEach:138,portsAgreementEach:32,portsHeaderEach:21},
    unknown:['full setup and transport','joint malicious generation and cross-chunk key enforcement',
      'real framing and scheduling','physical baseline, time and verification']};
  return {summary,rows,frames,limits:prices(rows,budget),amortized:amortized(rows,scenarios,budget)};
}
function verify({summary:m,frames,rows}){
  const a=require('../base/ScalePSI/v32/pool128.json');
  const ref=require('../base/ScalePSI/v32/account.json').models.find(x=>x.exact);
  assert.deepEqual([a.n,a.slots,a.K,a.D,a.actual,a.exact,a.orbits,a.expand,a.useOT],
    [n,m.shape.N,K,D,n/2,true,true,true,true]);
  for(const key of ['P','W','F']) assert.equal(m.shape[key],ref[key]);
  assert.equal(m.shape.J+1,ref.J);
  assert.equal(m.shape.J,a.extraStats.packCalls);
  for(const [k,x] of Object.entries(m.units)) assert.equal(x,ref[k],k);
  assert.equal(sum(Object.values(m.coordinates)),ref.unit);
  for(const [stage,expected] of [['aux',a.extraStats.lengths],['online',a.lengths]]){
    const actual=by(frames.filter(r=>r.stage===stage),r=>r.tag+'.'+roles.indexOf(r.role),v=>total(v,'bytes'));
    assert.deepEqual(actual,expected);
  }
  for(const [stage,key] of [['main','offlineConversion'],['tree','treeBytes'],['two','twoBytes'],
    ['aux','auxiliary'],['online','bytes']]) assert.equal(m.stages[stage].total,a[key]);
  const d=m.scenarios.dense;
  assert.equal(d.conversion.total+d.online.total+reserve,a.adapterSubtotal);
  assert.deepEqual([d.generation.total,d.main.total,d.cold],[251722125312,159136088064,254303278080]);
  assert.deepEqual(m.coordinates,{A:3887855872,B:4462941440});
  assert.deepEqual([d.chunks.calls,d.chunks.extra],[9279,98580096]);
  for(const r of rows){
    const width={NC:1,NR:1,NB:1,NL:128,map:0}[r.kind];
    assert.equal(r.coords,width*r.count);
    assert.equal(r.matrix,16*r.coords);
    assert.equal(r.adjust,r.kind==='NR'?0:r.matrix);
    if(r.coords) {
      assert.equal(r.sender,peer(r.holder));
      assert.equal(r['old'+r.holder],r.matrix);
      assert.equal(r['old'+r.sender],r.adjust);
      assert.equal(r['internal'+r.holder],r.matrix);
    }
    if(['longVOLE','tree','shortROT'].includes(r.group)||r.domain==='new') assert.equal(r.internal,r.dense);
    assert.equal(r.oldA+r.oldB,r.dense);assert.equal(r.internalA+r.internalB,r.internal);
    assert.equal(r.matrix+r.adjust,r.dense);
    assert.equal(r.dense-r.internal,selected(r,'internal')?r.adjust:0);
  }
  for(const [mode,c] of Object.entries(m.scenarios)){
    assert.equal(c.generation.total,total(rows,mode));
    assert.deepEqual(c.chunks,chunkPlan(rows,mode));
    assert.deepEqual(c.conversion,tally(frames.filter(f=>f.stage!=='online')));
    assert.deepEqual(c.online,tally(frames.filter(f=>f.stage==='online')));
    for(const group of ['main','other','generation','conversion','online'])
      assert.equal(c[group].total,c[group].A+c[group].B);
    assert.equal(c.generation.total,c.main.total+c.other.total);
    assert.equal(c.cold,c.generation.total+a.adapterSubtotal);
    assert.equal(c.chunks.A+c.chunks.B,c.chunks.extra);
    if(mode!=='dense') assert.equal(d.cold-c.cold,total(rows.filter(r=>selected(r,mode)),'adjust'));
  }
}
function csv(rows){
  const names=Object.keys(rows[0]);
  const cell=x=>{const s=String(x);assert(!/[",\r\n]/.test(s));return s;};
  return [names.join(','),...rows.map(r=>names.map(k=>cell(r[k])).join(','))].join('\n')+'\n';
}
function tables(data){
  return {'budget01.json':JSON.stringify(data.summary,null,2)+'\n',
    'consumers01.csv':csv(data.rows),'wire01.csv':csv(data.frames),'prices01.csv':csv(data.limits),
    'amortized01.csv':csv(data.amortized)};
}
module.exports={build,verify,tables,chunkPlan};
if(require.main===module){
  const arg=process.argv[2];
  assert([undefined,'--write','--check'].includes(arg));
  const data=build();verify(data);
  if(arg) for(const [name,value] of Object.entries(tables(data))){
    const file=path.join(__dirname,name);
    if(arg==='--write') fs.writeFileSync(file,value);
    else assert.equal(fs.readFileSync(file,'utf8').replaceAll('\r\n','\n'),value,name);
  }
  console.log(JSON.stringify(arg==='--check'?{verified:true,planning:data.summary.planning}:data.summary,null,2));
}
