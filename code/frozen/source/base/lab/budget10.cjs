'use strict';
// Counts and conditional implications. Never calls collect or writes records.
const assert=require('node:assert/strict');
const {fixtures,verify}=require('./ledger.cjs');
const {schedule}=require('./wire04.cjs');
const {audit:composition,queryBudget}=require('./composition04.cjs');
const {predict}=require('./budget09.cjs');
const {models}=require('../ScalePSI/v32/account.json');
const plan=require('../experiment.json');
const sum=xs=>xs.reduce((s,x)=>s+x,0);
const keys=['NC','NR','NB','NL'];

// Sum fresh coordinates by consumer and extended sender. A line owned by
// Alice is supplied by B. Count public frames only as evidence of demand.
function count(r,frames,model){
  const byUse={},directions={A:0,B:0};
  const units={NC:0,NR:0,NB:0,NL:0};
  const {n,slots:N,D,K,extraStats:a}=r;
  assert.deepEqual([n,N,D,K,r.expand,r.orbits,r.exact],[65536,66048,229,1024,true,true,model.exact]);
  const aux={},online={},groups=new Map();
  for(const f of frames){
    if(f.scope.startsWith('main')){
      if(!groups.has(f.scope))groups.set(f.scope,{});
      const g=groups.get(f.scope);
      if(['b','keyShare','t0','guardA','representatives','inverse','s','powers.response'].includes(f.tag)){
        assert(!Object.hasOwn(g,f.tag));
        g[f.tag]=f.bytes/16;
      }
    }else if(f.codec!=='adapter'){
      const d=f.scope==='aux'?aux:online;
      const key=f.tag+'.'+f.role;
      d[key]=(d[key]||0)+f.bytes;
    }
  }
  assert.deepEqual(aux,a.lengths);
  assert.deepEqual(online,r.lengths);
  assert.equal(groups.size,K);
  function add(label,sender,type,x){
    assert(Number.isSafeInteger(x)&&x>0&&keys.includes(type)&&[0,1].includes(sender),label);
    const width=type==='NL'?128:1;
    const v=byUse[label]??={A:0,B:0,bytes:0};
    const side=sender?'B':'A';
    units[type]+=x;
    v[side]+=x*width;
    directions[side]+=x*width;
    v.bytes+=x*width*(type==='NR'?16:32);
  }
  const field=(k,owner,x)=>add(k,1-owner,'NL',x);
  const bits=(k,owner,x)=>add(k,1-owner,'NB',x);
  let slots=0,expanded=0,single=0;
  for(let j=1;j<=D;j+=2)if(2*j<=D)expanded++;else single++;
  for(let i=0;i<K;i++){
    const g=groups.get('main'+i);
    const c=64+Number(i<512),L=(c+1)*D;
    assert.deepEqual(g,{b:D,keyShare:1,guardA:D,representatives:c*(expanded+single),
      s:L,t0:L,inverse:c,'powers.response':2});
    slots+=c;
    add('tree',0,'NC',31*8*D);
    field('main',1,g.b+g.keyShare+g.t0);
    field('main',0,g.guardA+g.s+g.inverse+c*single+1);
    bits('main',0,128*c*expanded);
  }
  assert.equal(slots,N);
  const lines=(k,i)=>aux[k+'.'+i]/16;
  const m=lines('blindB',1);
  assert.equal(m,2*a.mulCount);
  add('shortROT',0,'NR',744*m);
  add('longVOLE',0,'NL',m);
  add('longVOLE',1,'NL',lines('blindA',0));
  const masks=r.exact?[43,14,5,2,1]:[32,16,8,4,2,1];
  const boundaries=/^(den|sum|weighted|routing\.(left|right)|roots\.(left|right)|returnCheck\.(left|right))\.[01]$/;
  for(const i of [0,1]){
    field('supply',i,i?lines('mult',i)+lines('mulb',i):lines('mula',i)+lines('muls',i));
    field('local',i,lines('mullocal',i)+lines('mul.response',i)/2);
    // 32 lifted outputs and 96 fresh kernel coordinates per packed product.
    bits('decode',i,128*lines('decode',i));
    bits('gates',i,128*N+sum(masks.map((g,j)=>{
      const count=8*online['gate'+(j+1)+'.'+i];
      assert.equal(count,g*N);return count;
    })));
    bits('copy',i,2*8*aux['exportBit.'+i]); // old and new
    field('copy',i,2*lines('exportHide',i));
    // Alice's old input pad is qStart. The output copy is full-field in Bene.cs.
    bits('input',i,127*online['input.'+i]/16);
    bits('hash',i,128*online['hash.'+i]/16);
    field('witness',i,(online['weights.'+i]+online['quotient.'+i])/16);
    for(const [k,v] of Object.entries(online))if(k.endsWith('.'+i)){
      if(boundaries.test(k))field('boundaries',i,v/16);
      if(/^(Alice|Bob|Return)\.response\./.test(k))field('responses',i,v/16-1);
    }
  }
  field('copy',0,lines('exportQ',0));
  bits('route',0,8*aux['controls.0']);
  field('route',0,lines('indices',0)+lines('indices.response',0)/2);
  bits('flag',0,8*online['flag.0']);
  for(const k of keys)assert.equal(units[k],model[k],k);
  const unit=directions.A+directions.B;
  assert.equal(unit,model.unit);
  const bytes=sum(Object.values(byUse).map(r=>r.bytes));
  assert.equal(bytes,32*unit-16*units.NR);
  const first09=sum(['shortROT','tree','longVOLE','supply','main','local'].map(k=>byUse[k].bytes));
  const added=bytes-first09;
  // ot09.extend has a hard limit per call. Each call under this
  // specific policy starts new base OTs and includes its own tail/checks.
  const calls=sum(Object.values(directions).map(x=>Math.ceil(x/900000)));
  const extra=calls*(2*128*33+16*128+4*32); // S,R,tail,challenge,proof,accepted x2
  return {units,unit,byUse,directions,first09,added,bytes,calls,extra};
}

// Find the first integer denominator accepted by exactly the score expression,
// independently of threshold() in round 09. Check both adjacent integers.
function threshold(c,rule){
  assert(Number.isSafeInteger(c)&&c>0&&c<2**50);
  const [num,den,test]={
    at45:[20n,11n,b=>1-c/b>=plan.minReduction],
    at50:[2n,1n,b=>1-c/b>=0.5],
    at110:[10n,11n,b=>c/b<=plan.maxBytesRatio]
  }[rule];
  const exact=Number((BigInt(c)*num+den-1n)/den);
  let l=0,h=c*3;
  while(h-l>1){const m=Math.floor((h+l)/2);if(test(m))h=m;else l=m;}
  assert(test(h)&&!test(h-1));
  return {exact,scoreMin:h};
}
function globalCap({info,C,mode},G=1n<<40n){
  // Use the same global maximum in each of five distinct charged families
  // and again for other calls. Refresh is a subset of other.
  const {Qhit,B}=queryBudget(info,{tree:G,old:G,output:G,main:G,online:G,other:G,earlyRefresh:G});
  assert.equal(Qhit,5n*G);
  assert.equal(B,6n*G+BigInt(info.envelope));
  const S=10n**116n<<4160n, pow=k=>S>>BigInt(k);
  const v=2577n*(S/10n**116n)+3201n*(S/10n**16n)+(mode==='full'?0n:pow(48))
    +pow(65)+pow(4160)+(BigInt(C)+Qhit)*pow(128)+8n*B*B*pow(256);
  const limit=mode==='full'?3202n:3237n;
  const decimal=S/10n**16n;
  assert(v<limit*decimal&&limit*decimal<pow(40),'insufficient bound');
  return {G:String(G),Qhit:String(Qhit),B:String(B),upperUnits1e16:String((v+decimal-1n)/decimal)};
}
function audit(){
  const data=fixtures(),ledger=verify(data),old=predict(),checks=composition(false);
  return data.runs.map((r,i)=>{
    const {frames}=schedule(r.exact,'inventory10');
    const inv=count(r,frames,models[i]),l=ledger[i];
    if(i)assert.deepEqual([inv.first09,inv.byUse.main.bytes],[old.dense.generatorMin,old.dense.main.bytes]);
    const scenarios=[0,l.online.allowance].map(allowance=>{
      const online=l.online.total+allowance;
      const cold=online+l.offline+inv.bytes;
      return {allowance,online,at45:threshold(online,'at45'),at50:threshold(online,'at50'),
        cold,at110:threshold(cold,'at110'),freshCallsCold:cold+inv.extra,
        freshCallsAt110:threshold(cold+inv.extra,'at110')};
    });
    if(i)for(const [j,s] of scenarios.entries()){
      const ref=j?old.online.withAllowance:old.online.body;
      for(const key of ['at45','at50'])assert.deepEqual(s[key],ref[key]);
    }
    return {mode:l.mode,measured:false,condition:'v32 expanded topology, dense ot09, disjoint fresh generation',
      ...inv,scenarios,oracle:globalCap(checks[i])};
  });
}
module.exports={audit,count,threshold,globalCap};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
