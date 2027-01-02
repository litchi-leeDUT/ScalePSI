'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const {Worker,MessageChannel}=require('node:worker_threads');
const {createHash,randomUUID}=require('node:crypto');
const {verify}=require('../../base/lab/verifier08.cjs');
const {fixture}=require('../../base/lab/config05.cjs');
const {dictionary}=require('./wire.cjs');
const sha=x=>createHash('sha256').update(x).digest('hex');
const roles=['A','B'];
const inputs=p=>Object.fromEntries(roles.map(role=>[role,fixture({role,n:8,overlap:p.overlap,
  seed:sha('ScalePSI36/replay08/fixture/'+p.pair+'/'+p.overlap)})]));
// Legacy public-fixture batches are replay-only. Live contexts never read
// the overlap, fixture digest, trial index, ordering or fault marker.
function context(batch,p,nonce){
  assert.match(nonce,/^[a-f0-9-]{36}$/);
  return sha(JSON.stringify(['replay08/public',batch,nonce,p.mode,p.capacity??8,p.D??8]));
}
const pairs=['dense','batch1'];
function plans(group){
  if(group==='compare10'){
    const modes=['dense','slab10','slab13'];
    return [3,0,3,8,3].flatMap((overlap,i)=>modes.map((_,j)=>({pair:i+1,mode:modes[(j+i)%3],overlap})));
  }
  if(group==='compare09'){
    const modes=['dense','short','kept','wide'];
    return [3,0,3,8,3].flatMap((overlap,i)=>modes.map((_,j)=>({pair:i+1,mode:modes[(j+i)%4],overlap})));
  }
  if(group==='cap09')return ['dense','short','kept','wide'].map(mode=>({capacity:65,D:229,mode}));
  if(group==='stop09')return ['kept','wide'].map(mode=>({pair:1,mode,overlap:3,fault:{tag:'v2/9/w0/j7/open',role:'A'}}));
  if(group==='neutral')return [3,0,3,8,3].flatMap((overlap,i)=>
    (i%2?['short','dense']:['dense','short']).map(mode=>({pair:i+1,mode,overlap})));
  if(group==='short')return [3,0,3,8,3].flatMap((overlap,i)=>
    (i%2?['short','batch1','dense']:['dense','batch1','short']).map(mode=>({pair:i+1,mode,overlap})));
  if(group==='short65')return ['dense','short'].map(mode=>({capacity:65,D:229,mode}));
  if(group==='shortStop')return [{pair:1,mode:'short',overlap:3,fault:{tag:'j7/open',role:'A'}}];
  if(group==='small')return [3,0,3,8,3].flatMap((overlap,i)=>(i%2?pairs.slice().reverse():pairs)
    .map(mode=>({pair:i+1,mode,overlap}))).concat({pair:1,mode:'batch2',overlap:3});
  if(group==='stops')return [
    ['batch1','hello','A'],['dense','ext/A/proof','B'],['batch1','j7/open','A'],
    ['batch1','g0/left','A'],['batch1','refresh.open','A']
  ].map(([mode,tag,role])=>({pair:1,mode,overlap:3,fault:{tag,role}}));
  assert(['row','cap64','cap65'].includes(group));
  return pairs.map(mode=>({capacity:group==='row'?1:Number(group.slice(3)),D:229,mode}));
}
async function exchange(p,ctx,data,manifest){
  const {port1,port2}=new MessageChannel(),workers=[];
  try{
    return await Promise.all(roles.map((role,i)=>new Promise((resolve,reject)=>{
      const port=i?port2:port1,payload=data?new Uint8Array(data[role]).buffer:null;
      const workerData={role,context:ctx,mode:p.mode,capacity:p.capacity,port,payload,fault:p.fault,manifest};
      const w=new Worker(path.join(__dirname,'endpoint.cjs'),{
        workerData,transferList:payload?[port,payload]:[port],env:{},resourceLimits:{maxOldGenerationSizeMb:512}
      });
      workers.push(w);
      const timer=setTimeout(()=>reject(Error('timeout '+role)),300000);
      let result;
      w.once('message',x=>{
        if(x.error)reject(Error(role+' worker stopped\n'+x.error.join('\n')));
        else result=x;
      });
      w.once('error',reject);
      w.once('exit',code=>{
        clearTimeout(timer);
        if(!code&&result)resolve(result);
        else reject(Error(role+' worker exit '+code));
      });
    })));
  }finally{
    await Promise.all(workers.map(w=>w.terminate()));
    port1.close();port2.close();
  }
}
async function trial(batch,p,layouts){
  const nonce=randomUUID(),base=context(batch,p,nonce),data=p.capacity?null:inputs(p);
  const manifest=['short','kept','wide','slab10','slab13'].includes(p.mode)?require('./audit.cjs').expected(p).frames.filter(x=>x.phase==='correlation'):null;
  const ctx=manifest?dictionary(manifest).context(base):base;
  const [a,b]=await exchange(p,base,data,manifest);
  assert.deepEqual(a.frames,b.frames);
  assert.equal(a.info.transcript,b.info.transcript);
  const layout=(manifest?'short/':'')+sha(JSON.stringify(a.frames));layouts[layout]=a.frames;
  const sides=[a.info,b.info],sid=a.info.sid;
  let verdict=null;
  assert.equal(b.info.sid,sid);
  if(p.fault){
    assert(sides.every(x=>x.stop)&&!a.output&&!b.output);
  }else{
    assert(sides.every(x=>!x.stop)&&a.output&&b.output);
    const A=Buffer.from(a.output),B=Buffer.from(b.output);
    try{
      if(p.capacity)verdict=require('./table.cjs').inspect(p.capacity,A,B);
      else{
        const job={context:ctx,sid,kind:'candidate',n:8,overlap:p.overlap};
        const {ns,...checked}=verify(job,data,{A,B});verdict=checked;
      }
    }finally{A.fill(0);B.fill(0);}
  }
  const sent=sides.reduce((s,x)=>s+x.steps.reduce((t,z)=>t+z.sent,0),0);
  return {plan:p,nonce,layout,sides,sent,verdict};
}
async function run(group){
  const batch=randomUUID(),layouts={},runs=[];
  for(const p of plans(group)){
    const r=await trial(batch,p,layouts);runs.push(r);
    console.log(JSON.stringify({plan:p,sent:r.sent,frames:layouts[r.layout].length,stop:r.sides.map(x=>x.stop),
      ms:r.sides.map(x=>Math.round(x.steps.reduce((s,z)=>s+z.elapsedNs,0)/1e6))}));
  }
  const {account}=require('./audit.cjs');
  const accounting=Object.fromEntries(Object.entries(layouts).map(([k,f])=>[k,account(f,k.startsWith('short/'))]));
  return {group,batch,node:process.version,openssl:process.versions.openssl,platform:process.platform,
    scope:'local isolated workers, transferred frames, no network, fresh coins',runs,layouts,accounting};
}
module.exports={run,plans,trial,inputs,context,sha};
if(require.main===module)(async()=>{
  const [group,mode]=process.argv.slice(2);
  plans(group);
  assert([undefined,'--check','--record'].includes(mode));
  const file=path.join(__dirname,group+'.json');
  if(mode==='--record'&&fs.existsSync(file))throw Error('Archive exists. Use --check or run with the group name only.');
  const data=mode==='--check'?JSON.parse(fs.readFileSync(file,'utf8')):await run(group);
  const result=require('./audit.cjs').review(data,group);
  if(mode==='--record')fs.writeFileSync(file,JSON.stringify(data,null,1)+'\n',{flag:'wx'});
  console.table(result);
})().catch(e=>{console.error(e);process.exitCode=1;});
