'use strict';
// Read-only. No dependency on audit.cjs, compose.cjs, account.json or bound.json.
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const root = path.resolve(__dirname, '..');
const read = f => fs.readFileSync(path.join(root,f),'utf8').replace(/^\uFEFF/,'');
const raw = f => read('ScalePSI/v32/'+f);
const sum = xs => xs.reduce((a,b)=>a+b,0);
const n=65536, N=66048, K=1024, D=229, word=16, block=32, reserve=64*1024;

function fixtures() {
  return {
    runs: [64,128].map(bits=>JSON.parse(raw('pool'+bits+'.json'))),
    small: raw('pool.jsonl').trim().split(/\r?\n/).map(line=>JSON.parse(line)),
    paper: read('paper/ScalePSI_v34.tex')
  };
}

// Read each direction once. Check both the exact label set and the expected encoding size.
function partition(lengths) {
  const left = new Set(Object.keys(lengths)), bySide=[0,0], groups={};
  function take(group,name,sender,bytes) {
    const k=name+'.'+sender;
    assert(left.delete(k),'missing or reused '+k);
    const v=lengths[k];
    assert(Number.isSafeInteger(v) && v>0, k);
    assert.equal(v,bytes,k);
    bySide[sender]+=v;
    groups[group]=(groups[group]||0)+v;
  }
  function both(group,name,bytes) {
    for (const side of [0,1]) take(group,name,side,bytes);
  }
  function finish() {
    assert.deepEqual([...left],[],'unclassified '+[...left].join(', '));
    const total=sum(bySide);
    assert.equal(total,sum(Object.values(groups)));
    return {groups,bySide,total};
  }
  return {take,both,finish};
}

function online(r,gates) {
  const {take,both,finish}=partition(r.lengths);
  both('inputs','input',n*word);
  for(const label of ['commit','reveal']) both('inputs',label,32);
  take('layout','tau',0,N*17/8);
  take('layout','ratio',0,N*word);
  for(const [p,size] of [[0,N],[1,n]]) {
    for(const label of ['hash','weights']) take('witness',label,p,size*word);
    take('witness','quotient',p,2*word);
  }
  take('coefficients','coeff',1,K*D*word);
  both('placementDuplication','alpha',3*word);
  for(const [p,size] of [[0,N],[1,n]]) {
    for(const label of ['den','sum','weighted']) take('placementDuplication',label,p,size/block*word);
  }
  for(const side of ['left','right']) take('placementDuplication','routing.'+side,0,N/block*word);
  take('placementDuplication','roots.left',1,K/block*word);
  take('placementDuplication','roots.right',1,2*n/block*word);
  for(const [who,p] of [['Alice',0],['Bob',1],['Return',0]]) {
    const group=who==='Return'?'returnProof':'placementDuplication';
    take(group,who+'.fold',1-p,word);
    take(group,who+'.response',p,(block+2)*word);
  }
  both('entry','entry',N*word);
  if(!r.exact) for(const k of ['commit','open']) both('entry','projection.'+k,32);
  gates.forEach((g,i)=>both('gates','gate'+(i+1),N*g/8));
  for(const k of ['digest','salt']) both('seals','MAC.'+k,32*(gates.length+2));
  take('returnProof','returnPoint',1,2*word);
  for(const side of ['left','right']) take('returnProof','returnCheck.'+side,0,N/block*word);
  take('delivery','flag',0,N/8);
  both('delivery','last',n/8);
  for(const k of ['commit','open']) both('delivery','refresh.'+k,32);
  const result=finish(), g=result.groups;
  assert.equal(sum([g.inputs,g.layout,g.witness,g.coefficients,g.placementDuplication]),r.before);
  assert.equal(result.total,r.bytes);
  // A MAC label accumulates one send per opening layer.
  assert.equal(Object.keys(r.lengths).length+4*(gates.length+1),r.frames);
  const proof=g.placementDuplication+g.returnProof;
  const responses=sum(['Alice.response.0','Bob.response.1','Return.response.0'].map(k=>r.lengths[k]));
  return {...result,proof,responses,allowance:reserve,budget:result.total+reserve};
}

function auxiliary(r,F,J,W,layers) {
  const a=r.extraStats;
  const {take,both,finish}=partition(a.lengths);
  // Supply consumes two two-row columns per field product, across two key domains.
  const m=2*F;
  for (const [label,p,count] of [['blindB',1,m],['blindA',0,2*m],['mula',0,2*m],
      ['muls',0,2*m],['mult',1,2*m],['mulb',1,m],['multopen',0,m]]) {
    take('supply',label,p,count*word);
  }
  for(const label of ['shiftA','shiftB','mulcoin']) {
    for(const k of ['commit','open']) both('supply',label+'.'+k,32*2);
  }
  both('products','mullocal',F*word);
  both('products','mul.rho',J*word);
  both('products','mul.response',2*J*word);
  take('products','muldx',0,m*word);
  take('products','muldy',1,m*word);
  both('products','decode',(F-n)*word);
  for(const k of ['digest','salt']) both('seals','MAC.'+k,32*(2+2+J+J-1));
  take('route','controls',0,W/8);
  take('route','indices',0,W*word);
  take('route','indices.rho',1,layers*word);
  take('route','indices.response',0,layers*2*word);
  take('export','exportQ',0,n*word);
  both('export','exportBit',n/8);
  for(const k of ['exportHide','exportOpen']) both('export',k,word);
  for(const k of ['commit','open']) both('export','export.'+k,32);
  const aux=finish();
  assert.equal(aux.total,r.auxiliary);
  assert.equal(aux.total,a.pool+a.gates+a.routing+a.outputs);
  return aux;
}

function analyze(r,exact,small) {
  for (const [k,v] of Object.entries({n,slots:N,K,D,actual:n/2,exact,useOT:true,
      general:false,orbits:true,expand:true})) assert.equal(r[k],v,k);
  assert.match(r.mode,/ideal RCOT\/ROT, VOLE and aBit/);
  const gates=exact?[43,14,5,2,1]:[32,16,8,4,2,1], ternary=exact?[42,14,5,1,0]:[];
  const layers=2*Math.log2(2*n)-1, W=n*layers, chunks=N/512;
  // One product for fan-in two and four for fan-in three, 32 packed lanes.
  const bits=N*(sum(gates)+3*sum(ternary))+W;
  const F=bits/32+n, J=chunks*(gates.length+ternary.filter(Boolean).length)+layers+1;
  const a=r.extraStats;
  assert.deepEqual([a.packedBits,a.mulCount,a.batchCount,a.packCalls,a.poolCount],[bits,F,J,J-1,2]);
  const on=online(r,gates), aux=auxiliary(r,F,J,W,layers);

  // Full logs lack per-bucket maps. Sum the recorded 64-row template plus
  // the five row-dependent messages for every extra real or dummy row.
  const template=small.filter(x=>x.rows===64 && x.d===D && x.orbits && x.expand);
  assert.equal(template.length,1);
  const t=template[0], cols=t.lengths;
  assert.equal(t.bytes,sum(Object.values(cols)));
  const perRow=sum(['t0.1','s.0'].map(k=>cols[k]/65))+
    sum(['representatives.0','correction.0','inverse.0'].map(k=>cols[k]/64));
  assert.equal(perRow,word*(3*D+Math.ceil(D/2)));
  const main=K*t.bytes+(N-64*K)*perRow;
  const tree=sum([64,65].map(rows=>K/2*D*(31*7*word+15+15*(rows+2))));
  const two=2*F*(31*24-128)*3/8;
  assert.deepEqual([r.offlineConversion,r.treeBytes,r.twoCount,r.twoBytes],[main,tree,2*F,two]);
  const offline=r.treeBytes+r.offlineConversion+r.twoBytes+aux.total;
  const total=offline+on.total, budget=total+reserve;
  assert.equal(r.subtotal,on.budget+main+aux.total);
  assert.equal(r.adapterSubtotal,budget);
  const M=[5*N/block+3+N,5*n/block+3+K/block,2*N/block+1];
  const rows=[Math.ceil(N+67*K+4*F+5+3*n+0.5),N*D+K,2*(F+J),W+layers,
    2*(N+n+2)+2*N+K*D,sum(M)+3*33,K+2+2+J+J-1+gates.length+2];
  for(const p of [0,1]) assert.equal(K+(a.lengths['MAC.salt.'+p]+r.lengths['MAC.salt.'+p])/32,rows[6]);
  return {mode:exact?'full':'projected',online:on,tree,main,two,aux,offline,total,budget,
    localSeconds:[r.conversionSeconds,a.totalSeconds,r.totalSeconds].map(s=>s.toFixed(2)),
    table2:{F,J,M,rows,numerator:sum(rows)}};
}

function paperRows(tex,label,col) {
  const tables=tex.match(/\\begin\{table\}[\s\S]*?\\end\{table\}/g);
  assert.equal(tables.length,4);
  const table=tables.find(x=>x.includes('\\label{tab:'+label+'}'));
  assert(table,label);
  return table.split('\\midrule').slice(1).join('\n').split('\\bottomrule')[0]
    .split(/\r?\n/).filter(line=>line.includes('&')).map(line=>{
      const value=line.split('&').at(col-2).replace(/\\textbf|[{},\\\s]/g,'');
      assert.match(value,/^\d+(?:\.\d+|\/\d+)?$/);
      return value;
    });
}

function verify({runs,small,paper}) {
  assert.equal(runs.length,2);
  const result=runs.map((r,i)=>analyze(r,i===1,small));
  for(const [i,m] of result.entries()) {
    const {online:o,table2:t}=m, g=o.groups;
    const expected={
      budget:[...t.rows,t.numerator],
      online:[g.inputs,g.layout,g.witness,g.coefficients,g.placementDuplication,g.entry,
        g.gates,g.seals,g.returnProof,g.delivery,o.total,o.allowance,o.budget],
      offline:[m.tree,m.main,m.two,m.aux.total,m.offline,m.budget,...m.localSeconds]
    };
    for (const [label,cells] of Object.entries(expected)) {
      const values=paperRows(paper,label,i);
      // The last line is a claim about the harness. No per-position log was retained.
      if(label==='offline') assert.equal(values.pop(),n+'/'+n);
      assert.deepEqual(values,cells.map(String),'paper '+label+' '+m.mode);
    }
    assert.equal(o.proof,397328);
    assert.equal(o.responses,1632);
  }
  return result;
}
module.exports={fixtures,verify};
if(require.main===module) console.log(JSON.stringify(verify(fixtures()),null,2));
