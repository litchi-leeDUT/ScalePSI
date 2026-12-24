'use strict';
// Only synthetic input preflight and read-only scoring. No adapter execution.
const fs=require('node:fs');
const path=require('node:path');
const crypto=require('node:crypto');
const assert=require('node:assert/strict');
const root=path.resolve(__dirname,'..');
const hash=b=>crypto.createHash('sha256').update(b).digest('hex');
const lock='962d3f23b6594e17587249db500192811c9f2b79c3c38ea3a5492b3eca4c59fc';
const fixed=Object.freeze({
  baseline:'sh-doprf-ccs26-circuit-psi',candidate:'scalepsi-full',
  n:65536,overlap:32768,keyBits:127,securityBits:128,threads:1,profile:'LAN',
  trials:5,minReduction:0.45,maxBytesRatio:1.1,maxTimeRatio:1.1
});
function validate(p) {
  assert.deepEqual(p,fixed,'main experiment changed');
  assert.equal(hash(JSON.stringify(p)),lock,'plan serialization changed, affecting seeds');
}
function dataSeed(trial) {
  assert(Number.isInteger(trial) && trial>=1 && trial<=fixed.trials);
  return hash('ScalePSI-data-v1/'+lock+'/'+trial);
}

// Generate just one side. These bytes are public fixtures and never protocol coins.
function dataset(trial,side) {
  assert(['A','B'].includes(side));
  const seed=dataSeed(trial), {n,overlap}=fixed;
  const stream=(tag,size)=>crypto.createHash('shake256',{outputLength:size})
    .update('ScalePSI-input-v1/'+seed+'/'+tag,'ascii').digest();
  const data=Buffer.concat([stream('common',16*overlap),stream(side,16*(n-overlap))]);
  for(let k=15;k<data.length;k+=16) data[k]&=127;
  const random=stream('shuffle/'+side,8*n);
  let pos=0;
  for(let i=n-1;i>0;i--) {
    const limit=Math.floor(2**32/(i+1))*(i+1);
    let x;
    do { x=random.readUInt32LE(pos); pos+=4; } while(x>=limit);
    const j=x%(i+1);
    for(let b=0;b<16;b++) {
      const u=16*i+b, v=16*j+b, t=data[u];
      data[u]=data[v]; data[v]=t;
    }
  }
  return data;
}

function keySet(buf) {
  assert.equal(buf.length,16*fixed.n);
  const keys=new Set();
  for(let i=0;i<buf.length;i+=16) {
    assert(buf[i+15]<128,'key width');
    assert(buf.readBigUInt64LE(i+8)!==0n || buf.readBigUInt64LE(i)>1n,'reserved key');
    keys.add(buf.toString('hex',i,i+16));
  }
  assert.equal(keys.size,fixed.n,'duplicate input');
  return keys;
}
function checkPair(a,b) {
  const A=keySet(a), B=keySet(b);
  let count=0;
  for(const k of A) if(B.has(k)) count++;
  assert.equal(count,fixed.overlap,'workload overlap');
  return {A:hash(a),B:hash(b)};
}
function schedule(p) {
  validate(p);
  const rows=[];
  for(let trial=1;trial<=p.trials;trial++) {
    const datasetHash=checkPair(dataset(trial,'A'),dataset(trial,'B'));
    const order=trial%2?['baseline','candidate']:['candidate','baseline'];
    const jobs=order.map(kind=>{
      const label=String(trial).padStart(3,'0')+'-'+kind;
      return {kind,system:p[kind],sessionSuffix:'-'+trial+'-'+kind,
              labels:[label+'-A',label+'-B']};
    });
    rows.push({trial,seed:dataSeed(trial),datasetHash,jobs});
  }
  return rows;
}

// Match the collector's label and plan algorithm. Do not load the collector.
function preflight() {
  assert(Number(process.versions.node.split('.')[0])>=22,'Node 22+');
  const tool=name=>path.join(root,'tools',name+'.cjs');
  assert.equal(hash(fs.readFileSync(tool('score'))),
    'c62576996ce6ee4a41a6f95cc6d53a7cc61bd5b701c0e4862182e8389d35ff70');
  assert.equal(hash(fs.readFileSync(tool('collect'))),
    'a8ff5b0a33e7b948c4ae544726bcc7e657558b96e9349392c870af77c9e7884e');
  const s=require(tool('score')), p=s.read(path.join(root,'experiment.json'));
  s.validate(p);
  const rows=schedule(p);
  assert.equal(s.planHash(p),lock);
  for(const row of rows) {
    assert.equal(row.seed,s.seed(p,row.trial));
    for(const job of row.jobs)
      assert.deepEqual(job.labels,['A','B'].map(side=>s.id(row.trial,job.kind,side)));
  }
  assert.equal(hash(JSON.stringify(rows)),
    '652ee45a18b3ad6bb87f90737494344765bd477898ff6ecf89b84061d5bbca3d',
    'pre-registered seed, dataset or order drift');
  return {p,rows,s};
}

function audit({p,rows,s}) {
  const dir=path.join(root,'measurements');
  if(fs.existsSync(dir)) assert(!fs.lstatSync(dir).isSymbolicLink(),'linked measurements');
  const scored=s.score(dir,p);
  const missing=[], mismatched=[];
  for(const row of rows) for(const job of row.jobs) for(const [i,label] of job.labels.entries()) {
    const base=path.join(dir,label);
    if(!fs.existsSync(base)) {missing.push(label);continue;}
    const st=fs.lstatSync(base);
    if(st.isSymbolicLink() || !st.isDirectory()) {mismatched.push(label);continue;}
    const metric=path.join(base,'metrics.json');
    if(!fs.existsSync(metric)) {missing.push(label+'/metrics.json');continue;}
    const info=fs.lstatSync(metric);
    if(!info.isFile() || info.size>16*1024*1024) { mismatched.push(label);continue; }
    try {
      const key=['A','B'][i];
      if(s.read(metric).datasetHash!==row.datasetHash[key]) mismatched.push(label);
    } catch { mismatched.push(label); }
  }
  const ok=scored.status==='paired-records-checked' && !missing.length && !mismatched.length;
  return {status:ok?'records-checked-manual-review-required':'unverified',
    pairCountByScore:scored.pairCount,missing,mismatched,errors:scored.errors,
    ...(ok?{records:scored}:{})};
}

module.exports={validate,dataset,checkPair,preflight,audit};
if(require.main===module) {
  const args=process.argv.slice(2);
  assert(!args.length || (args.length===1 && args[0]==='--audit'),'usage: node lab/plan.cjs [--audit]');
  const context=preflight();
  if(args.length) {
    const r=audit(context);
    console.log(JSON.stringify(r,null,2));
    if(r.status==='unverified') process.exitCode=2;
  } else {
    console.log(JSON.stringify({mode:'plan-only',plan:context.p,planHash:lock,trials:context.rows},null,2));
  }
}
