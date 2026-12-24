'use strict';
// Conditional budgets only. No measurements, clock extrapolation or literature denominator.
const fs=require('node:fs'),path=require('node:path');
const assert=require('node:assert/strict');
const {hash}=require('../tools/score.cjs');
const {validate}=require('./plan.cjs');
const {verify,fixtures}=require('./ledger.cjs');
const {audit}=require('./schedule03.cjs');
const {floor}=require('./bound06.cjs');
const p=require('../experiment.json');
const sum=obj=>Object.values(obj).reduce((s,v)=>s+v,0);
function sources(){
  const read=name=>fs.readFileSync(path.join(__dirname,'../ScalePSI/v32',name));
  const list=read('SHA256SUMS');
  assert.equal(hash(list),'f8953b2788303dc00cb8514254c3812f70654648f0d74d6c973f9053d5094d36');
  const pinned=new Map(list.toString().trim().split(/\r?\n/).map(line=>line.split('  ').reverse()));
  for(const f of ['Columns.cs','Local.cs','Auxiliary.cs','pool.jsonl','pool128.json','pool64.json'])
    assert.equal(hash(read(f)),pinned.get(f),f);
}
// Count fresh field / bit pads in a main table. A constant, linear image,
// correction or opened offset never gets a second base-generation charge.
function table(rows,d,orbits){
  assert(Number.isSafeInteger(rows)&&rows>0&&rows<=65&&Number.isSafeInteger(d)&&d>0&&d<=229);
  assert.equal(typeof orbits,'boolean');
  const length=(rows+1)*d;
  let expanded=0,single=0,covered=0;
  for(let j=1;j<=d;j++){
    if(orbits&&j%2===0)continue;
    if(orbits&&2*j<=d)expanded++;else single++;
    for(let k=j;k<=d;k*=2){covered++;if(!orbits)break;}
  }
  assert.equal(covered,d);
  const fields={b:d,keyShare:1,guardA:d,t0:length,s:length,inverse:rows,powerMask:1,
    singlePowers:single*rows};
  const bits=128*rows*expanded;
  return {fields,bits,expanded,single,coordinates:128*sum(fields)+bits};
}
function mainDemand(data,topology){
  const {slots,K,D,n}=data.runs[1];
  assert.deepEqual([slots,K,D,n],[66048,1024,229,65536]);
  const [r]=data.small.filter(v=>v.rows===64&&v.d===D&&v.orbits&&v.expand);
  const base=table(64,D,true);
  for(const [label,key] of [['b.1','b'],['keyShare.1','keyShare'],['guardA.0','guardA'],
      ['t0.1','t0'],['s.0','s'],['inverse.0','inverse']])
    assert.equal(r.lengths[label],16*base.fields[key],label);
  assert.equal(r.lengths['representatives.0'],16*64*(base.single+base.expanded));
  const fields={};
  let bits=0,coordinates=0;
  for(let i=0;i<K;i++){
    const t=table(64+Number(i<slots-n),D,true);
    for(const [k,v] of Object.entries(t.fields))fields[k]=(fields[k]||0)+v;
    bits+=t.bits;coordinates+=t.coordinates;
  }
  assert.equal(fields.t0,topology.retained);
  assert.equal(fields.s,topology.retained);
  assert.equal(fields.b,topology.mainCols);
  assert.equal(fields.inverse,slots);
  assert.equal(coordinates,128*(2*topology.retained+2*topology.mainCols+2*K+slots*(1+Math.ceil(D/2))));
  return {fields,bits,coordinates,bytes:32*coordinates};
}
function threshold(bytes,num,den,passes){
  assert(Number.isSafeInteger(bytes)&&bytes>0);
  const exact=Number((BigInt(bytes)*BigInt(num)+BigInt(den-1))/BigInt(den));
  assert(Number.isSafeInteger(exact)&&Number.isSafeInteger(exact+1));
  // score.cjs uses binary64 and computes 1 - (candidate / baseline) first.
  const scoreMin=passes(exact)?exact:exact+1;
  assert(passes(scoreMin)&&!passes(scoreMin-1));
  return {exact,scoreMin};
}
function online(bytes){
  return {candidate:bytes,at45:threshold(bytes,20,11,b=>1-bytes/b>=p.minReduction),
    at50:threshold(bytes,2,1,b=>1-bytes/b>=0.5)};
}
function cold(bytes){
  return {candidate:bytes,at110:threshold(bytes,10,11,b=>bytes/b<=p.maxBytesRatio)};
}
function predict(){
  validate(p);
  sources();
  const data=fixtures(),ledger=verify(data)[1],full=audit()[1];
  assert.equal(ledger.mode,'full');
  const prior=floor(full),main=mainDemand(data,full);
  const {lengths}=data.runs[1].extraStats;
  for(const side of [0,1]){
    assert.equal(lengths['mullocal.'+side],16*full.F);
    assert.equal(lengths['mul.response.'+side],32*full.J);
  }
  const localFields={products:2*full.F,proofMasks:2*full.J};
  const localBytes=sum(localFields)*128*32;
  const generatorMin=prior.payloadFloor+main.bytes+localBytes;
  const {total,budget,offline,online:o}=ledger;
  assert.equal(offline+o.total,total);
  assert.equal(offline+o.budget,budget);
  return {kind:'conditional-prediction-only',measured:false,
    assumption:'v32 full payloads plus separate fresh dense OT generation as in ot09, no fusion or reuse',
    excludes:'other authenticated pads, points, tail, checks, headers and any extra setup or transport',
    online:{body:online(o.total),withAllowance:online(o.budget),allowance:o.allowance},
    conversion:offline,withoutGenerator:{body:cold(total),withAllowance:cold(budget)},
    dense:{prior:prior.raw,priorMin:prior.payloadFloor,main,localFields,localBytes,generatorMin,
      body:cold(total+generatorMin),withAllowance:cold(budget+generatorMin)},
    time:'No wall-time prediction. Each passing pair needs baselineMs >= candidateMs * 10 / 11.'};
}
module.exports={predict,online,cold,table,mainDemand};
if(require.main===module)console.log(JSON.stringify(predict(),null,2));
