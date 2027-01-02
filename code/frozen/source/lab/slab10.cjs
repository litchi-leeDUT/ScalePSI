'use strict';
// Isolated point-to-point generation only. Parent checks synthetic outputs
// after both endpoints stop. The archive contains no projections or seeds.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {Worker,MessageChannel,isMainThread,workerData,parentPort}=require('node:worker_threads');
const {createHash,randomBytes}=require('node:crypto');
const {Wire}=require('./replay08/endpoint.cjs');
const {dictionary}=require('./replay08/wire.cjs');
const {candidate}=require('./filter09.cjs');
const {generatePlan,stats}=require('./plan09.cjs');
const {bank}=require('./bank10.cjs');
const {word}=require('./barrier07.cjs');
const {encode,mul}=require('../base/lab/field02.cjs');
const hash=x=>createHash('sha256').update(x).digest('hex');
const roles=['A','B'];
const cases=['A:50000','A:262144','B:262144','B:50000','A:stop'];
function spec(id){
  assert(cases.includes(id));
  const [H,s]=id.split(':'),stop=s==='stop',n=stop?3:262145;
  const limits=stop?{field:1,single:2,cap:64}:{single:Number(s)};
  const items=[{name:'main/'+H,sender:H==='A'?'B':'A',count:n}];
  const plan=generatePlan(items,[],10,limits);
  const fault=stop?{role:'A',tag:'v2/9/w1/j7/open'}:null;
  return {H,stop,n,limits,items,plan,fault};
}
async function endpoint({role,port,base,id}){
  const {H,stop,n,limits,items,plan,fault}=spec(id);
  const io=new Wire({role,port,fault,manifest:plan.frames});
  const pool=bank(role,plan.blocks,9*2**20),key=word(randomBytes(16));
  let refused=null,output;
  try{
    await io.setup(io.codec.context(base));io.advance('correlation');
    await candidate(10,pool)(io,key,0n,items,1,limits);
    await pool.confirm(io);io.codec.complete(io.frames.length);
    await io.finish();
  }catch(e){
    pool.abort();
    if(!stop||e.message!=='joint opening')throw e;
    refused=e.message;
  }
  io.checkpoint();
  if(!refused){
    const bytes=role===H?32:16;
    output=Buffer.alloc(16+bytes*n);
    if(role!==H)encode([key]).copy(output);
    for(let at=0;at<n;at+=4093){
      const rows=pool.ports.lines('old',H,'field',Math.min(4093,n-at));
      encode(rows.flatMap(w=>role===H?[w.t,w.v]:[w.t])).copy(output,16+at*bytes);
    }
    pool.exhaust();
  }
  parentPort.postMessage({side:{role,sid:io.sid,steps:io.steps,transcript:io.log.digest('hex'),
    layout:hash(JSON.stringify(io.frames)),stage:io.stage,bank:pool.stats(),refused},out:output?.buffer},
    output?[output.buffer]:[]);
}
async function trial(id){
  const {port1,port2}=new MessageChannel(),workers=[],base=randomBytes(32).toString('hex');
  try{
    const results=await Promise.all(roles.map((role,i)=>new Promise((resolve,reject)=>{
      const port=i?port2:port1;
      const w=new Worker(__filename,{workerData:{role,port,base,id},transferList:[port],env:{},
        resourceLimits:{maxOldGenerationSizeMb:512}});
      workers.push(w);
      const timer=setTimeout(()=>reject(Error('timeout')),300000);
      w.once('message',x=>x.failed?reject(Error(x.failed)):resolve(x));
      w.once('error',reject);
      w.once('exit',c=>{clearTimeout(timer);reject(Error('exit '+c));});
    })));
    const {H,n,stop}=spec(id);
    let checked=0,external=0;
    if(stop)assert(results.every(x=>!x.out));
    else{
      const [h,v]=[H===roles[0]?0:1,H===roles[0]?1:0].map(i=>Buffer.from(results[i].out));
      try{
        const k=word(v);external=h.length+v.length;
        assert.equal(external,32+48*n);
        for(let i=0;i<n;i++){
          const t=word(h,16+32*i),x=word(h,32+32*i);
          assert((word(v,16+16*i)^t)===mul(k,x),'main authentication');checked++;
        }
      }finally{h.fill(0);v.fill(0);}
    }
    return {id,base,checked,external,sides:results.map(x=>x.side)};
  }finally{await Promise.all(workers.map(w=>w.terminate()));port1.close();port2.close();}
}
function review(data){
  const {account}=require('./replay08/audit.cjs');
  assert.deepEqual(data.runs.map(x=>x.id),cases);
  const seen=new Set();
  return data.runs.map(({id,base,checked,external,sides})=>{
    const {H,n,plan,stop,fault,limits}=spec(id);
    const first=require('./replay08/audit.cjs').expected({mode:'dense'}).frames.slice(0,4);
    const frames=first.concat(stop?plan.frames.slice(0,plan.frames.findIndex(x=>x.tag===fault.tag)+1):plan.frames);
    const {tally,ext}=account(frames,true);
    assert.equal(ext.length,2*plan.blocks.length);
    assert.equal(checked,stop?0:n);assert.equal(external,stop?0:32+48*n);
    const [a,b]=sides;
    assert.equal(a.sid,b.sid);assert.equal(a.transcript,b.transcript);
    for(const x of [base,a.sid]){assert.match(x,/^[a-f0-9]{64}$/);assert(!seen.has(x));seen.add(x);}
    for(const [j,x] of sides.entries()){
      assert.equal(x.role,roles[j]);assert.equal(x.steps.length,2);
      assert.equal(x.layout,hash(JSON.stringify(frames)));
      assert.equal(x.refused,stop?'joint opening':null);
      const stride=x.role===H?32:16,bytes=stride*n,peak=stop?2*stride:bytes;
      assert.deepEqual(x.bank,{bytes,peak,live:0,used:checked,wiped:peak,state:'closed'});
      assert.deepEqual(x.stage,stats(plan.ws,x.role,stop?1:-1,limits.cap));
      for(const [i,z] of x.steps.entries()){
        const p=sides[1-j].steps[i],phase=['setup','correlation'][i];
        assert.equal(z.phase,phase);assert.equal(z.sent,tally[phase][x.role]);assert.equal(z.sent,p.received);
        assert.equal(z.tx,p.rx);assert.match(z.tx,/^[a-f0-9]{64}$/);
        assert(z.elapsedNs>0&&z.samples>0&&z.high.sharedRss>0&&z.userUs+z.systemUs>=0);
      }
    }
    const r=tally.correlation;
    return {id,checked,A:r.A,B:r.B,frames:r.frames,total:276+r.A+r.B,
      slowMs:Math.max(...sides.map(x=>x.steps.reduce((a,y)=>a+y.elapsedNs,0)))/1e6};
  });
}
async function main(opt){
  assert([undefined,'--record','--check'].includes(opt));
  const file=path.join(__dirname,'slab10.json');
  if(opt==='--record')assert(!fs.existsSync(file));
  const data=opt==='--check'?JSON.parse(fs.readFileSync(file,'utf8')):
    {node:process.version,platform:process.platform,scope:'synthetic main fields only, same host workers',runs:[]};
  if(opt!=='--check')for(const id of cases){
    const r=await trial(id);data.runs.push(r);console.log(id,r.checked);
  }
  console.table(review(data));
  if(opt==='--record')fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n',{flag:'wx'});
}
module.exports={review,spec};
if(!isMainThread)endpoint(workerData).catch(e=>parentPort.postMessage({failed:
  e.stack.split('\n').filter(x=>x.startsWith('    at ')).slice(0,6).join('\n')})).finally(()=>workerData.port.close());
else if(require.main===module)main(process.argv[2]).catch(e=>{console.error(e);process.exitCode=1;});
