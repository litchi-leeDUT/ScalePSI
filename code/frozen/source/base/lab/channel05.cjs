'use strict';
const net=require('node:net'), crypto=require('node:crypto');
const {setTimeout:delay}=require('node:timers/promises');
const {requireOK,counts,phases}=require('./config05.cjs');
const host='127.0.0.1';
const other=side=>side==='A'?'B':'A';
const sum=x=>Object.values(x).reduce((a,b)=>a+b,0);
function listen(port,onReady,ms) {
  return new Promise((resolve,reject)=>{
    const server=net.createServer({allowHalfOpen:true});
    const timer=setTimeout(()=>{server.close();reject(Error('accept timeout'));},ms);
    server.once('error',err=>{clearTimeout(timer);reject(err);});
    server.on('connection',socket=>{
      clearTimeout(timer);
      server.close();
      resolve(socket);
    });
    server.maxConnections=1;
    server.listen({host,port,exclusive:true},()=>onReady(server.address().port));
  });
}
async function connect(port,ms) {
  const until=performance.now()+ms;
  for(let i=0;i<40;i++){
    try {
      return await new Promise((resolve,reject)=>{
        const s=net.createConnection({port,host,allowHalfOpen:true});
        const timer=setTimeout(()=>s.destroy(Error('connect timeout')),Math.max(1,until-performance.now()));
        s.once('connect',()=>{clearTimeout(timer);resolve(s);});
        s.once('error',err=>{clearTimeout(timer);reject(err);});
      });
    }catch(err){
      if(err.code!=='ECONNREFUSED'||performance.now()>=until)throw err;
      await delay(50);
    }
  }
  throw Error('retry limit');
}
async function open(role,port,onReady=()=>{},ms=15000) {
  requireOK(Number.isInteger(port)&&port>=(role==='A'?0:1)&&port<=65535,'port');
  const s=role==='A'?await listen(port,onReady,ms):await connect(port,ms);
  s.setNoDelay(true);
  const limit=setTimeout(()=>s.destroy(Error('session timeout')),60000);
  s.once('close',()=>clearTimeout(limit));
  s.setTimeout(ms,()=>s.destroy(Error('idle timeout')));
  s.on('error',()=>{}); // next read/write observes failure, including between frames
  return new Channel(role,s);
}
function header(phase,role,serial,tag,length) {
  requireOK(/^[A-Za-z0-9./_-]{1,64}$/.test(tag)&&Number.isSafeInteger(length)&&
    length>0&&length<=4*1024*1024,'frame bounds');
  const b=Buffer.alloc(16+tag.length);
  b.write('SP05',0);b[4]=phase;b[5]=role.charCodeAt(0);
  b.writeUInt16BE(tag.length,6);b.writeUInt32BE(serial,8);b.writeUInt32BE(length,12);
  b.write(tag,16,'ascii');
  return b;
}
class Channel {
  constructor(role,s) {
    this.role=role;this.peer=other(role);this.s=s;
    this.source=s[Symbol.asyncIterator]();this.buf=Buffer.alloc(0);
    this.serial=0;this.sent=counts();this.received=counts();this.phase=0;
    this.log=crypto.createHash('sha256');
  }
  advance(name) {
    requireOK(phases[this.phase+1]===name,'phase');
    this.phase++;
    if(name==='online')this.onlineStart=process.hrtime.bigint();
  }
  async take(n) {
    const out=Buffer.alloc(n);
    let i=0;
    while(i<n){
      if(!this.buf.length){
        const {done,value}=await this.source.next();
        requireOK(!done,'truncated');this.buf=value;
      }
      const k=this.buf.copy(out,i,0,Math.min(this.buf.length,n-i));
      i+=k;this.buf=this.buf.subarray(k);
    }
    return out;
  }
  // Length, phase, role, serial and label all come from local control flow.
  async frame(tag,role,len,own) {
    const h=header(this.phase,role,this.serial,tag,len),phase=phases[this.phase];
    let data;
    if(role===this.role) {
      requireOK(Buffer.isBuffer(own)&&own.length===len,'send length');
      const record=Buffer.concat([h,own]);
      await new Promise((ok,fail)=>this.s.write(record,e=>e?fail(e):ok()));
      data=own;this.sent[phase]+=record.length;
    } else {
      requireOK(role===this.peer,'sender');
      requireOK((await this.take(16)).equals(h.subarray(0,16)),'header');
      requireOK((await this.take(tag.length)).equals(h.subarray(16)),'label');
      data=await this.take(len);
      this.received[phase]+=h.length+len;
    }
    this.log.update(h).update(data);
    this.serial++;
    return data;
  }
  async both(tag,own,verify=()=>{}) {
    let peer;
    for(const r of ['A','B']){
      const out=await this.frame(tag,r,own.length,own);
      if(r===this.peer){verify(out);peer=out;}
    }
    return peer;
  }
  digest(){return this.log.copy().digest();}
  async agree(tag) {
    const expected=this.digest();
    await this.both(tag,expected,b=>requireOK(b.equals(expected),'transcript'));
  }
  async setup(context) {
    const label=Buffer.from(context,'hex');
    await this.both('hello',Buffer.concat([label,crypto.randomBytes(32)]),
      b=>requireOK(b.subarray(0,32).equals(label),'context'));
    await this.agree('ready');
    this.sid=this.digest().toString('hex');
  }
  stopped() {
    // At rejection, charge unread/partial socket bytes to the local phase
    // waiting for the next frame. They do not count as accepted frames.
    const phase=phases[this.phase],sent={...this.sent},received={...this.received};
    const pendingWrite=this.s.bytesWritten-sum(sent),pendingRead=this.s.bytesRead-sum(received);
    sent[phase]+=pendingWrite;received[phase]+=pendingRead;
    return {phase,frames:this.serial,sent,received,pendingWrite,pendingRead,
      written:this.s.bytesWritten,read:this.s.bytesRead};
  }
  async complete() {
    requireOK(phases[this.phase]==='online','unfinished');
    await this.agree('deliver');
    await new Promise((ok,fail)=>this.s.end(e=>e?fail(e):ok()));
    requireOK(!this.buf.length&&(await this.source.next()).done,'trailing bytes');
    requireOK(this.s.bytesWritten===sum(this.sent)&&this.s.bytesRead===sum(this.received),'socket ledger');
    return {sent:this.sent,received:this.received,frames:this.serial,
      written:this.s.bytesWritten,read:this.s.bytesRead};
  }
}
module.exports={open,header};
