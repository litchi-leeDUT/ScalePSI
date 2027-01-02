'use strict';
// Honest-execution test backend only. No malicious base OT, extension checks,
// or v32 joint-port claim. All private choices and keys are generated locally.
const crypto=require('node:crypto');
const {requireOK}=require('./config05.cjs');
const {vec,Q}=require('./field02.cjs');
const random=n=>crypto.randomBytes(n);
const size=n=>Math.ceil(n/8);
const bit=(b,i)=>(b[i>>3]>>(i&7))&1;
const set=(b,i,x)=>{b[i>>3]|=x<<(i&7);};
function packed(b,n) {
  requireOK(b.length===size(n)&&(!(n%8)||!(b.at(-1)>>(n%8))),'packed bits');
  return b;
}
const word=(b,i)=>b.readBigUInt64LE(16*i)|(b.readBigUInt64LE(16*i+8)<<64n);
const put=(b,i,x)=>{b.writeBigUInt64LE(BigInt.asUintN(64,x),16*i);b.writeBigUInt64LE(x>>64n,16*i+8);};
const dbl=x=>((x<<1n)&(Q-1n))^(x>>127n?135n:0n);
const curve='prime256v1';
function pair(){
  const k=crypto.createECDH(curve);
  k.generateKeys();
  return k;
}
// A valid random point without a known private scalar, sampled by x and parity.
function decoy(){
  for(;;){
    const p=random(33);p[0]=2|(p[0]&1);
    try{return crypto.ECDH.convertKey(p,curve,undefined,undefined,'compressed');}
    catch(e){if(e.code!=='ERR_CRYPTO_OPERATION_FAILED')throw e;}
  }
}
const bytesOf=k=>k.getPublicKey(undefined,'compressed');
function expand(k,p,domain,j,t,length) {
  requireOK(p[0]===2||p[0]===3,'point encoding');
  return crypto.createHash('shake256',{outputLength:length}).update(domain+'/base/'+j+'/'+t+'/')
    .update(k.computeSecret(p)).digest();
}
// Transpose a 128 by 8*rowBytes bit matrix, LSB first.
function transpose(rows,rowBytes) {
  const out=Buffer.alloc(rowBytes*128);
  rows.forEach((r,j)=>{
    for(let i=0;i<rowBytes*8;i++)out[16*i+(j>>3)]|=bit(r,i)<<(j&7);
  });
  return out;
}
function hashColumns(cols,domain,n) {
  const out=Buffer.alloc(n*16);
  const block=Buffer.alloc(52);
  crypto.createHash('sha256').update(domain+'/column').digest().copy(block);
  for(let i=0;i<n;i++){
    block.writeUInt32LE(i,32);
    cols.copy(block,36,16*i,16*i+16);
    crypto.createHash('sha256').update(block).digest().copy(out,16*i,0,16);
  }
  return out;
}
function budget(n,sender) {
  // Each direction: 251 bit products, 446 bit MACs, two sets of field MACs.
  // A also supplies power x coefficient and input pad x output mask.
  return (251+446)*n+128*(2*n*n+6*n)+(sender==='A'?128*n*n+n:0);
}
async function generate(io,sender,n) {
  const send=io.role===sender,receiver=send?io.peer:io.role;
  const m=budget(n,sender),w=size(m),tag='rot/'+sender;
  const domain='SP05/'+io.sid+'/'+tag+'/'+m;
  // The extended sender is the chooser of 128 base keys. Its peer cannot
  // distinguish real points from decoys in the honest sampling experiment.
  const s=send?random(16):null,keys=send?vec(128,pair):null;
  const points=await io.frame(tag+'/pairs',sender,256*33,send?Buffer.concat(
    vec(256,j=>bit(s,j>>1)===(j&1)?bytesOf(keys[j>>1]):decoy())):null);
  const k=send?null:pair();
  const pub=await io.frame(tag+'/base',receiver,33,send?null:bytesOf(k));
  const choices=send?null:random(w);
  const u=send?null:Buffer.alloc(128*w);
  const rows=send?keys.map((key,j)=>expand(key,pub,domain,j,bit(s,j),w)):vec(128,j=>{
    const branch=t=>expand(k,points.subarray(66*j+33*t,66*j+33*(t+1)),domain,j,t,w);
    const a=branch(0),b=branch(1);
    for(let i=0;i<w;i++)u[w*j+i]=a[i]^b[i]^choices[i];
    return a;
  });
  const correction=await io.frame(tag+'/matrix',receiver,128*w,u);
  if(send)for(let j=0;j<128;j++)if(bit(s,j))
    for(let i=0;i<w;i++)rows[j][i]^=correction[w*j+i];
  // IKNP columns Q_i = T_i + choice_i * s. No pool crosses a session.
  const cols=transpose(rows,w);
  const a=hashColumns(cols,domain,m);
  if(send)for(let i=0;i<m*16;i++)cols[i]^=s[i%16];
  const b=send?hashColumns(cols,domain,m):null;
  let used=0;
  async function cross(label,x,y,width=1,binary=false) {
    const count=x.length*width,base=used;
    requireOK(x.length===y.length&&[1,128].includes(width)&&(!binary||width===1)&&base+count<=m,'pool');
    used+=count;
    const d=Buffer.alloc(size(count));
    if(!send)for(let i=0;i<count;i++){
      const v=Number((y[Math.floor(i/width)]>>BigInt(i%width))&1n);
      set(d,i,v^bit(choices,base+i));
    }
    const name=sender+'/'+label;
    const swap=packed(await io.frame(name+'/choice',receiver,d.length,d),count);
    const z=Buffer.alloc(binary?size(count):16*count);
    const out=Array(x.length).fill(0n);
    if(send){
      for(let j=0,i=0;j<x.length;j++){
        let v=x[j];
        for(let h=0;h<width;h++,i++){
          const l=word(a,base+i),r=word(b,base+i);
          out[j]^=bit(swap,i)?r:l;
          const t=l^r^v;
          if(binary)set(z,i,Number(t&1n));else put(z,i,t);
          v=dbl(v);
        }
      }
    }
    const delta=await io.frame(name+'/adjust',sender,z.length,z);
    if(binary)packed(delta,count);
    if(!send)for(let j=0,i=0;j<y.length;j++){
      for(let h=0;h<width;h++,i++){
        const v=(y[j]>>BigInt(h))&1n;
        out[j]^=word(a,base+i)^(v?(binary?BigInt(bit(delta,i)):word(delta,i)):0n);
      }
    }
    return binary?out.map(x=>x&1n):out;
  }
  return {cross,exhaust:()=>requireOK(used===m,'unused OT')};
}
module.exports={generate,budget,size,packed,bit,set};
