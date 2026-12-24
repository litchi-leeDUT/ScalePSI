'use strict';
const {workerData,parentPort,threadId,isMainThread}=require('node:worker_threads');
const {on}=require('node:events');
const {createHash,randomBytes}=require('node:crypto');
const assert=require('node:assert/strict');
const {header}=require('../../base/lab/channel05.cjs');
const {phases,input}=require('../../base/lab/config05.cjs');
const {execute}=require('../../base/lab/protocol05.cjs');
const {envelope}=require('../../base/lab/verifier08.cjs');
const {grouped}=require('../../base/lab/fold09.cjs');
const {offline:dense}=require('../../base/lab/offline09.cjs');
const {offline}=require('../offline06.cjs');
const {staged}=require('./stage.cjs');
const {dictionary}=require('./wire.cjs');
const sha=()=>createHash('sha256');
const now=process.hrtime.bigint;
const expectedErrors=new Set(['peer closed','joint opening','left commitment','refresh','OT consistency','context']);
class Wire {
  constructor({role,port,fault,manifest}){
    assert(['A','B'].includes(role));
    this.role=role;this.peer=role==='A'?'B':'A';this.fault=fault;
    this.port=port;this.source=on(port,'message',{close:['close']});
    this.phase=0;this.log=sha();this.frames=[];this.steps=[];this.stage=null;
    this.codec=manifest?dictionary(manifest):null;
    this.fold09=(_,c,s,w)=>grouped(c,s,w);
    this.begin();
  }
  sample(){
    const {heapUsed,external,arrayBuffers,rss}=process.memoryUsage();
    for(const [k,v] of Object.entries({heapUsed,external,arrayBuffers,sharedRss:rss}))
      this.high[k]=Math.max(this.high[k]||0,v);
    this.samples++;
  }
  begin(){
    this.high={};this.samples=0;
    this.bytes={sent:0,received:0};this.stream={sent:sha(),received:sha()};
    this.start=now();this.cpu=process.threadCpuUsage();this.sample();
  }
  checkpoint(){
    this.sample();
    const cpu=process.threadCpuUsage(this.cpu);
    this.steps.push({phase:phases[this.phase],elapsedNs:Number(now()-this.start),
      userUs:cpu.user,systemUs:cpu.system,high:this.high,samples:this.samples,...this.bytes,
      tx:this.stream.sent.digest('hex'),rx:this.stream.received.digest('hex')});
  }
  advance(name){
    assert.equal(name,phases[this.phase+1]);
    if(this.phase===1)this.codec?.complete(this.frames.length);
    this.checkpoint();this.phase++;this.begin();
  }
  async next(){
    const {done,value}=await this.source.next();
    if(done)throw Error('peer closed');
    return value[0];
  }
  async frame(tag,role,len,data){
    const mine=role===this.role,d=mine?'sent':'received',phase=phases[this.phase];
    const full=header(this.phase,role,this.frames.length,tag,len);
    const codec=this.phase===1?this.codec:null;
    const h=codec?codec.encode(full):full;
    let buf;
    if(mine){
      assert(Buffer.isBuffer(data)&&data.length===len);
      buf=Buffer.alloc(h.length+len);h.copy(buf);data.copy(buf,h.length);
      if(this.fault?.tag===tag&&this.fault.role===role){
        const i=tag==='hello'?h.length:buf.length-1;
        buf[i]^=1;data=Buffer.from(buf.subarray(h.length));
      }
    }else{
      const packet=await this.next();
      assert(packet instanceof ArrayBuffer&&role===this.peer);
      buf=Buffer.from(packet);
      assert(buf.length===len+h.length&&h.equals(buf.subarray(0,h.length)),'wire header');
      if(codec)assert(codec.decode(buf.subarray(0,12),this.frames.length).equals(full));
      data=buf.subarray(h.length);
    }
    // Keep all canonical labels in transcript agreements. Hash actual
    // transport bytes independently at both endpoints for measurement.
    this.log.update(full).update(data);this.stream[d].update(buf);
    const bytes=buf.length;
    if(mine)this.port.postMessage(buf.buffer,[buf.buffer]);
    this.bytes[d]+=bytes;this.frames.push({phase,tag,role,len});this.sample();
    return data;
  }
  async both(tag,own,verify=()=>{}){
    let result;
    for(const r of ['A','B']){
      const x=await this.frame(tag,r,own.length,own);
      if(r===this.peer){verify(x);result=x;}
    }
    return result;
  }
  async agree(tag){
    const h=this.log.copy().digest();
    await this.both(tag,h,x=>assert(h.equals(x),'transcript'));
  }
  async setup(context){
    const id=Buffer.from(context,'hex');
    assert.equal(id.length,32);
    await this.both('hello',Buffer.concat([id,randomBytes(32)]),x=>assert(id.equals(x.subarray(0,32)),'context'));
    await this.agree('ready');
    this.sid=this.log.copy().digest('hex');
  }
  async finish(){
    this.port.postMessage(null);assert.equal(await this.next(),null);
  }
  async complete(){
    assert.equal(this.phase,3);
    await this.agree('deliver');await this.finish();
    return {sid:this.sid};
  }
}
async function main(job){
  const {role,mode,capacity}=job;
  const data=capacity?null:Buffer.from(job.payload);
  const values=data?input(data,8):null;
  const inputHash=data?sha().update(data).digest('hex'):null;
  data?.fill(0);
  const table=capacity?require('./table.cjs'):null;
  const io=new Wire(job);
  const context=io.codec?io.codec.context(job.context):job.context;
  let stop=null,output,mainBank;
  try{
    await io.setup(context);
    const trees=require('../plan09.cjs').widths[mode],limits={single:262144};
    if(mode.startsWith('slab')){
      assert(!capacity);
      const spec=require('../offline06.cjs').plan(8);
      const blocks=require('../filter09.cjs').windows(spec.items,trees,limits).flat();
      mainBank=require('../bank10.cjs').bank(role,blocks,1<<20);
    }
    const take=trees?require('../filter09.cjs').candidate(trees,mainBank):staged;
    const issue=mainBank?(...args)=>take(...args,limits):take;
    if(capacity)output=await table.run(io,mode==='dense'?mode:'batch1',capacity,issue);
    else{
      const f=mode==='dense'?dense:(...args)=>offline(...args,2,mode==='batch2'?2:1,issue,mainBank);
      const {delivery}=await execute(io,values,f);
      output=delivery;
    }
  }catch(e){
    mainBank?.abort();
    if(!expectedErrors.has(e.message))throw e;
    stop=e.message;
  }
  io.checkpoint();
  if(output&&!capacity){
    const b=envelope({kind:'candidate',sid:io.sid,context,n:8},role,output);
    output.fill(0);output=b;
  }
  const info={role,threadId,context,sid:io.sid??null,inputHash,stop,stage:io.stage,
    transcript:io.log.digest('hex'),steps:io.steps};
  parentPort.postMessage({info,frames:io.frames,output:output?.buffer},output?[output.buffer]:[]);
}
module.exports={Wire};
if(!isMainThread&&require.main===module)main(workerData).catch(e=>{
  // Never serialize assertion operands or private material.
  parentPort.postMessage({error:String(e.stack).split('\n').filter(x=>x.startsWith('    at ')).slice(0,5)});
}).finally(()=>workerData.port.close());
