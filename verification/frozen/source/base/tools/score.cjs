'use strict';
const fs = require('node:fs'), path = require('node:path'), crypto = require('node:crypto');
const keys = ['setup','correlation','preprocess','online'];
const hash = s => crypto.createHash('sha256').update(s).digest('hex');
const read = f => JSON.parse(fs.readFileSync(f,'utf8').replace(/^\uFEFF/,''));
const ensure = (v,s) => { if (!v) throw Error(s); };
const planHash = p => hash(JSON.stringify(p));
function validate(p) {
  for(const k of ['n','trials','threads','keyBits','securityBits']) ensure(Number.isSafeInteger(p[k])&&p[k]>0,k);
  ensure(p.n===65536 && p.trials>=5 && p.trials<=100 && p.securityBits>=128 && p.keyBits===127,'主实验须为 2^16，127 位键，计算安全至少 128 位，5–100 对');
  ensure(Number.isInteger(p.overlap)&&p.overlap>=0&&p.overlap<=p.n,'overlap');
  for(const k of ['baseline','candidate','profile']) ensure(typeof p[k]==='string' && /^[a-z0-9_.-]{2,80}$/i.test(p[k]),k);
  ensure(p.baseline!==p.candidate,'对照与方案相同');
  for(const k of ['minReduction','maxBytesRatio','maxTimeRatio']) ensure(Number.isFinite(p[k]) && p[k]>0,k);
  ensure(p.minReduction<1,'降幅');
}
const id = (trial,kind,side)=>String(trial).padStart(3,'0')+'-'+kind+'-'+side;
const seed = (p,trial)=>hash('ScalePSI-data-v1/'+planHash(p)+'/'+trial);
const median = xs=>{const v=[...xs].sort((a,b)=>a-b);return (v[Math.floor((v.length-1)/2)]+v[Math.floor(v.length/2)])/2;};
function stats(xs) {
  const m=median(xs);
  return {median:m,min:Math.min(...xs),max:Math.max(...xs),mad:median(xs.map(v=>Math.abs(v-m)))};
}
function validateRaw(p,r,trial,kind,side,session) {
  const want={system:p[kind],role:side,trial,session,seed:seed(p,trial),n:p.n,overlap:p.overlap,
    keyBits:p.keyBits,securityBits:p.securityBits,threads:p.threads,profile:p.profile,mode:'physical-two-host',
    realCorrelation:true,includesAllCosts:true,correct:true,authenticated:true,malicious:true};
  for(const [k,v] of Object.entries(want)) ensure(r[k]===v,'实测字段不符 '+k);
  if(kind==='candidate') ensure(r.hiddenCardinality===true,'待测方案未声明隐藏基数');
  ensure(typeof r.hiddenCardinality==='boolean','缺少基数泄露说明');
  for(const k of ['sent','received']) {
    ensure(r[k] && Object.keys(r[k]).sort().join(',')===[...keys].sort().join(','),'阶段名称错误 '+k);
    for(const key of keys) ensure(Number.isSafeInteger(r[k][key])&&r[k][key]>=0,'字节错误 '+key);
  }
  ensure(Number.isFinite(r.totalMs)&&Number.isFinite(r.onlineMs)&&r.onlineMs>0&&r.totalMs>=r.onlineMs,'非法计时');
  for(const k of ['datasetHash','buildHash']) ensure(/^[0-9a-f]{64}$/.test(r[k]),'需要 SHA-256 '+k);
}
function score(root,p) {
  validate(p);
  const errors=[], pairs=[], seen=new Map(), expected=new Set();
  function stable(k,v) {
    ensure(!seen.has(k)||seen.get(k)===v,'不一致 '+k);
    seen.set(k,v);
  }
  function load(trial,kind,side) {
    const label=id(trial,kind,side), dir=path.join(root,label);
    const data=file=>{
      const f=path.join(dir,file);
      ensure(fs.existsSync(f),'缺少 '+label+'/'+file);
      const info=fs.lstatSync(f);
      ensure(info.isFile() && info.size<=16*1024*1024,'非常规或过大文件 '+file);
      return fs.readFileSync(f);
    };
    ensure(!fs.existsSync(dir)||!fs.lstatSync(dir).isSymbolicLink(),'禁止链接 '+label);
    const rec=JSON.parse(data('capture.json').toString('utf8'));
    const bytes=data('metrics.json'),r=JSON.parse(bytes.toString('utf8').replace(/^\uFEFF/,''));
    for(const [file,sig] of [['stdout.log',rec.stdoutHash],['stderr.log',rec.stderrHash]]) ensure(hash(data(file))===sig,'日志摘要错误 '+file);
    ensure(hash(bytes)===rec.rawHash&&rec.exit===0 && rec.plan===planHash(p) && rec.label===label,'记录或计划不匹配');
    ensure(rec.confirmIndependentHosts===true && rec.confirmSameConditions===true,'缺少物理主机与环境确认');
    for(const k of ['host','machine','networkId','study']) ensure(typeof rec[k]==='string'&&rec[k].trim().length>0,'缺少 '+k);
    const session=rec.study+'-'+String(trial)+'-'+kind;
    validateRaw(p,r,trial,kind,side,session);
    stable('study',rec.study);stable('network',rec.networkId);
    stable('machine-'+side,rec.machine);stable('host-'+side,rec.host.toLowerCase());
    stable('binary-'+kind+'-'+side,r.buildHash);
    stable('data-'+trial+'-'+side,r.datasetHash);
    stable('leakage-'+kind,r.hiddenCardinality);
    return {r,rec};
  }
  for(let i=1;i<=p.trials;i++) for(const k of ['baseline','candidate'])for(const s of ['A','B'])expected.add(id(i,k,s));
  const entries=fs.existsSync(root)?fs.readdirSync(root):[];
  const extra=entries.filter(e=>!expected.has(e));
  if(extra.length)errors.push('测量目录含计划外文件或失败轮次 '+extra.slice(0,5).join(', '));
  for(let trial=1;trial<=p.trials;trial++){
    const row={trial};
    for(const kind of ['baseline','candidate']){
      try{
        const a=load(trial,kind,'A'),b=load(trial,kind,'B');
        ensure(a.rec.machine!==b.rec.machine && a.rec.host.toLowerCase()!==b.rec.host.toLowerCase(),'相同主机');
        const stages={};
        for(const phase of keys) {
          const x=a.r.sent[phase],y=b.r.sent[phase];
          ensure(x===b.r.received[phase] && y===a.r.received[phase],'双向收发不符 '+phase);
          stages[phase]=x+y;
        }
        const total=keys.reduce((s,k)=>s+stages[k],0);
        ensure(Number.isSafeInteger(total)&&stages.online>0 && stages.correlation>0 && stages.preprocess>0,'缺少基础生成、离线或在线计量');
        row[kind]={stages,online:stages.online,total,ms:Math.max(a.r.totalMs,b.r.totalMs),onlineMs:Math.max(a.r.onlineMs,b.r.onlineMs)};
      }catch(e){errors.push('第 '+trial+' 对 '+kind+' '+e.message);}
    }
    if(row.candidate && row.baseline) {
      const a=row.candidate,b=row.baseline;
      row.reduction=1-a.online/b.online;row.bytesRatio=a.total/b.total;row.timeRatio=a.ms/b.ms;
      pairs.push(row);
    }
  }
  const result={status:'unverified',plan:p,pairCount:pairs.length,pairs,errors};
  if(errors.length||pairs.length!==p.trials)return result;
  result.metrics={};
  for(const k of ['reduction','bytesRatio','timeRatio'])result.metrics[k]=stats(pairs.map(x=>x[k]));
  const m=result.metrics;
  result.onlineTarget=m.reduction.median>=p.minReduction;
  result.totalTarget=m.bytesRatio.median<=p.maxBytesRatio&&m.timeRatio.median<=p.maxTimeRatio;
  result.status='paired-records-checked';
  result.cardinality={candidate:seen.get('leakage-candidate'),baseline:seen.get('leakage-baseline')};
  result.note='仅核对配对记录、日志摘要与门槛。物理隔离、实现安全、功能差异及计费完整性需另行复核。';
  return result;
}
function summary(r) {
  if(r.status==='unverified') return '双机证据待核实，完整配对 '+r.pairCount+'/'+r.plan.trials+'。'+(r.errors[0]||'');
  return '成对在线降幅中位数 '+(100*r.metrics.reduction.median).toFixed(2)+'%，总字节比 '+r.metrics.bytesRatio.median.toFixed(4)+'，总时长比 '+r.metrics.timeRatio.median.toFixed(4)+'。在线门槛 '+(r.onlineTarget?'达到':'未达到')+'，总成本门槛 '+(r.totalTarget?'达到':'未达到')+'。'+r.note;
}
module.exports={score,summary,validate,validateRaw,id,read,hash,seed,planHash,ensure};
if(require.main===module){
  const w=path.dirname(__dirname),p=read(path.join(w,'experiment.json'));
  const s=score(path.join(w,'measurements'),p);
  console.log(summary(s)); console.log(JSON.stringify(s,null,2));
  if(s.status==='unverified')process.exitCode=2;
}
