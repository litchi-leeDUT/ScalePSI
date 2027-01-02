'use strict';
// In-memory, single-bucket regression. No socket calls. The peer port carries
// only protocol frames. The parent gets the final local share and public ledger.
const {isMainThread,workerData,parentPort}=require('node:worker_threads');
const {on}=require('node:events');
const {createHash,randomBytes}=require('node:crypto');
const {phases,counts,input,requireOK:check}=require('./config05.cjs');
const {header}=require('./channel05.cjs');
const {execute}=require('./protocol05.cjs');
const {offline}=require('./offline09.cjs');
const {fold}=require('./ot09.cjs');
const {grouped}=require('./fold09.cjs');
const {hash}=require('../tools/score.cjs');
const {envelope}=require('./verifier08.cjs');
const sha=()=>createHash('sha256');

class MemoryChannel {
  constructor(role,port){
    this.role=role;
    this.peer=role==='A'?'B':'A';
    this.port=port;
    this.source=on(port,'message',{close:['close']});
    this.phase=0;this.serial=0;
    this.sent=counts();this.received=counts();
    this.written=0;this.read=0;
    this.log=sha();this.layout=sha();
    this.directions={sent:sha(),received:sha()};
    this.checkpoints=[];this.streams=[];
    this.cpu=process.threadCpuUsage?.();
    this.start=process.hrtime.bigint();
  }
  checkpoint(){
    const elapsedNs=Number(process.hrtime.bigint()-this.start);
    const cpu=this.cpu&&process.threadCpuUsage(this.cpu);
    const phase=phases[this.phase],{written,read}=this;
    this.checkpoints.push({phase,written,read,elapsedNs,
      ...(cpu?{userUs:cpu.user,systemUs:cpu.system}:{})});
    const row={phase};
    for(const d of ['sent','received']){
      row[d]=this.directions[d].digest('hex');
      this.directions[d]=sha();
    }
    this.streams.push(row);
  }
  advance(name){
    check(phases[this.phase+1]===name,'phase');
    this.checkpoint();
    this.phase++;
  }
  async receive(){
    const next=await this.source.next();
    check(!next.done,'premature close');
    return next.value[0];
  }
  async frame(tag,role,len,own){
    const h=header(this.phase,role,this.serial,tag,len);
    const mine=role===this.role,d=mine?'sent':'received';
    let wire;
    if(mine){
      check(Buffer.isBuffer(own)&&own.length===len,'send length');
      wire=Buffer.alloc(h.length+len);h.copy(wire);own.copy(wire,h.length);
      this.written+=wire.length;
    }else{
      const ab=await this.receive();
      check(role===this.peer&&ab instanceof ArrayBuffer,'frame');
      wire=Buffer.from(ab);
      this.read+=wire.length;
      check(wire.length===h.length+len&&h.equals(wire.subarray(0,h.length)),'header');
    }
    this[d][phases[this.phase]]+=wire.length;
    this.directions[d].update(wire);
    this.log.update(wire);this.layout.update(h);
    this.serial++;
    if(!mine)return wire.subarray(h.length);
    this.port.postMessage(wire.buffer,[wire.buffer]);
    return own;
  }
  async both(tag,own,verify=()=>{}){
    let peer;
    for(const r of ['A','B']){
      const data=await this.frame(tag,r,own.length,own);
      if(r===this.peer){verify(data);peer=data;}
    }
    return peer;
  }
  async agree(tag){
    const expected=this.log.copy().digest();
    await this.both(tag,expected,b=>check(b.equals(expected),'transcript'));
  }
  async setup(context){
    const c=Buffer.from(context,'hex');
    await this.both('hello',Buffer.concat([c,randomBytes(32)]),
      b=>check(b.subarray(0,32).equals(c),'context'));
    await this.agree('ready');
    this.sid=this.log.copy().digest('hex');
  }
  async complete(){
    check(phases[this.phase]==='online','incomplete');
    await this.agree('deliver');
    this.port.postMessage(null);
    check((await this.receive())===null,'trailing bytes');
    const {sent,received,written,read,sid}=this;
    return {sent,received,written,read,sid,frames:this.serial,layout:this.layout.digest('hex')};
  }
}
function instrument(io,variant){
  check(['original','grouped'].includes(variant),'fold variant');
  const compute=variant==='grouped'?grouped:fold;
  const samples=[];
  io.fold09=(sender,columns,choices,weights)=>{
    check(sender===['A','B'][samples.length]&&io.phase===1,'fold order');
    const start=process.hrtime.bigint();
    const result=compute(columns,choices,weights);
    const ns=Number(process.hrtime.bigint()-start);
    samples.push({sender,columns:columns.length/16,ns});
    return result;
  };
  return samples;
}
async function run({role,port,context,data,variant}){
  check(['A','B'].includes(role)&&data instanceof ArrayBuffer&&
    /^[0-9a-f]{64}$/.test(context)&&data.byteLength>=16&&data.byteLength<=256,'input');
  const b=Buffer.from(data),n=b.length/16;
  const values=input(b,n),datasetHash=hash(b);
  b.fill(0);
  const io=new MemoryChannel(role,port);
  const samples=instrument(io,variant);
  await io.setup(context);
  const {ledger,delivery}=await execute(io,values,offline);
  io.checkpoint();
  const {checkpoints,streams}=io;
  const totalMs=checkpoints[3].elapsedNs/1e6,onlineMs=(checkpoints[3].elapsedNs-checkpoints[2].elapsedNs)/1e6;
  const frame=envelope({kind:'candidate',sid:ledger.sid,context,n},role,delivery);
  delivery.fill(0);
  check(frame.byteLength===frame.buffer.byteLength,'delivery ownership');
  parentPort.postMessage({variant,samples,public:{role,context,datasetHash,...ledger,totalMs,onlineMs,
    checkpoints,audit08:{streams}},delivery:frame.buffer},[frame.buffer]);
}
if(!isMainThread)run(workerData).catch(()=>{
  parentPort.postMessage({abort:true});
}).finally(()=>workerData.port.close());
module.exports={MemoryChannel,instrument};
