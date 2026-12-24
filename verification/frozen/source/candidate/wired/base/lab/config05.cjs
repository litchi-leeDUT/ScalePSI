'use strict';
// Collector envelope, public fixtures and a strict separation between test and study.
const fs=require('node:fs'), path=require('node:path'), crypto=require('node:crypto');
const {seed,hash,planHash}=require('../tools/score.cjs');
const {validate}=require('./plan.cjs');
const {decode}=require('./field02.cjs');
const requireOK=(ok,why)=>{if(!ok)throw Error(why);};
const phases=['setup','correlation','preprocess','online'];
const counts=()=>Object.fromEntries(phases.map(p=>[p,0]));
const system='scalepsi-lab05';
function small(n,overlap) {
  requireOK(Number.isSafeInteger(n)&&n>=1&&n<=16&&Number.isSafeInteger(overlap)&&
    overlap>=0&&overlap<=n,'size');
  return {baseline:'unused-lab05',candidate:system,n,overlap,keyBits:127,securityBits:128,
    threads:1,profile:'loopback',trials:5,minReduction:0.45,maxBytesRatio:1.1,maxTimeRatio:1.1};
}
function environment(plan,role,dir,trial=1,study='debug05') {
  return {SCALEPSI_PLAN:JSON.stringify(plan),SCALEPSI_ROLE:role,SCALEPSI_TRIAL:String(trial),
    SCALEPSI_SESSION:study+'-'+trial+'-candidate',SCALEPSI_DATA_SEED:seed(plan,trial),
    SCALEPSI_SYSTEM:plan.candidate,SCALEPSI_METRICS:path.join(dir,role+'.json')};
}
function parse(env,side,makePlan=small) {
  const e=k=>env['SCALEPSI_'+k];
  const p=JSON.parse(e('PLAN')),role=e('ROLE'),trial=Number(e('TRIAL')),session=e('SESSION');
  requireOK(['A','B'].includes(role)&&role===side,'role');
  requireOK(Number.isSafeInteger(trial)&&String(trial)===e('TRIAL')&&trial>=1&&trial<=p.trials,'trial');
  requireOK(typeof session==='string'&&new RegExp('^[A-Za-z0-9_-]{3,48}-'+trial+'-candidate$').test(session),'session');
  requireOK(p.candidate===e('SYSTEM')&&seed(p,trial)===e('DATA_SEED'),'system or seed');
  const file=e('METRICS');
  requireOK(typeof file==='string'&&path.isAbsolute(file),'path');
  if(p.candidate==='scalepsi-full') {
    validate(p);
    throw Error('physical adapter unavailable');
  }
  const {n,overlap,keyBits,securityBits,threads,profile}=p;
  requireOK(JSON.stringify(p)===JSON.stringify(makePlan(n,overlap)),'test plan');
  // Only an immediate, non-linked scratch directory. Never a collector path.
  const dir=path.dirname(file);
  requireOK(path.dirname(dir)===__dirname&&/^\.run05-[a-zA-Z0-9_-]+$/.test(path.basename(dir))&&
    file===path.join(dir,role+'.json')&&fs.lstatSync(dir).isDirectory()&&
    fs.realpathSync(dir)===path.join(fs.realpathSync(__dirname),path.basename(dir))&&
    !fs.existsSync(file),'test destination');
  const labels={system:p.candidate,role,trial,session,seed:e('DATA_SEED'),n,overlap,keyBits,securityBits,threads,profile};
  const context=hash(JSON.stringify([planHash(p),system,session,trial,labels.seed]));
  return {file,labels,context};
}
function buildHash() {
  const h=crypto.createHash('sha256');
  for(const name of ['endpoint05','control05','config05','channel05','pool05','protocol05','field02','plan','../tools/score']) {
    h.update(name+'\0').update(hash(fs.readFileSync(path.join(__dirname,name+'.cjs'))));
  }
  return h.update(hash(fs.readFileSync(process.execPath))).digest('hex');
}
// Same SHAKE streams and Fisher-Yates convention as plan.cjs, for one side only.
function fixture({n,overlap,seed,role}) {
  const stream=(tag,size)=>size?crypto.createHash('shake256',{outputLength:size})
    .update('ScalePSI-input-v1/'+seed+'/'+tag).digest():Buffer.alloc(0);
  const b=Buffer.concat([stream('common',16*overlap),stream(role,16*(n-overlap))]);
  for(let j=15;j<b.length;j+=16)b[j]&=127;
  const tape=stream('shuffle/'+role,8*n);
  let at=0;
  for(let i=n;i>1;i--){
    let x;
    do{x=tape.readUInt32LE(at);at+=4;}while(x>=Math.floor(2**32/i)*i);
    const j=x%i;
    for(let k=0;k<16;k++){
      const s=16*j+k,t=16*(i-1)+k;
      [b[s],b[t]]=[b[t],b[s]];
    }
  }
  return b;
}
function input(b,n) {
  requireOK(Buffer.isBuffer(b)&&b.length===16*n,'input length');
  const values=decode(b,n);
  requireOK(values.every(x=>x>1n&&x<(1n<<127n)),'input range');
  requireOK(new Set(values).size===n,'duplicate');
  return values;
}
module.exports={requireOK,phases,counts,small,environment,parse,buildHash,fixture,input};
