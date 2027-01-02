'use strict';
// Experimental fixed-difference pool. Only for internal W in this laboratory.
// Reuses ot09's P-256 addition, wire rules and fold09's checked calculation.
// No ROT output on this path. Never use its columns again as other ports.
const crypto=require('node:crypto');
const {combine,extend,correlated}=require('../base/lab/ot09.cjs');
const {grouped}=require('../base/lab/fold09.cjs');
const {bit}=require('../base/lab/pool05.cjs');
const {vec,mul,encode,decode,Q}=require('../base/lab/field02.cjs');
const {recipe,bank}=require('../base/lab/ports09.cjs');
const {requireOK:check}=require('../base/lab/config05.cjs');
const random=crypto.randomBytes;
const shake=(label,data,width)=>crypto.createHash('shake256',{outputLength:width})
  .update(label).update(data).digest();

// Fresh base OTs with prescribed branch vector on S, as in base/lab/ot09.cjs.
// 'key' (little endian) exists on S alone. R owns the two expansion rows.
async function baseRows(io,sender,key,width,prefix,domain){
  const send=io.role===sender;
  const keys=vec(128,()=>crypto.createECDH('prime256v1'));
  const pubs=keys.map(x=>x.generateKeys(undefined,'compressed'));
  const point=(buf,i)=>buf.subarray(33*i,33*(i+1));
  const A=await io.frame(prefix+'S',send?io.peer:io.role,4224,send?null:Buffer.concat(pubs));
  const reply=send?Buffer.concat(pubs.map((pub,i)=>{
    const shifted=combine(pub,point(A,i),1n);
    return bit(key,i)?shifted:pub;
  })):null;
  const B=await io.frame(prefix+'R',sender,4224,reply);
  return keys.map((k,i)=>{
    const a=point(A,i),b=point(B,i);
    const row=(j,p)=>shake(domain+'row/'+i+'/'+j+'/',Buffer.concat([a,b,k.computeSecret(p)]),width);
    if(send) return row(bit(key,i),a);
    const other=combine(b,a,-1n);
    return [row(0,b),row(1,other)];
  });
}

// Horner aggregation over X^128 + X^7 + X^2 + X + 1. The validator sees
// no choice bits. Alignment and 128 check coordinates stay outside the cursor.
function cursor(columns,choices,count){
  check(Number.isSafeInteger(count)&&count>0&&count<=900000,'column count');
  const width=Math.ceil(count/8)+16;
  check(columns.length===128*width&&(choices===null||choices.length===width),'column buffers');
  let offset=0,closed=false;
  return {
    take(n,w){
      check(!closed&&Number.isSafeInteger(n)&&n>0&&[1,127,128].includes(w)&&
        n<=Math.floor((count-offset)/w),'fixed cursor');
      const start=offset;
      offset+=n*w;
      return vec(n,i=>{
        let v=0n,t=0n;
        for(let j=w-1;j>=0;j--){
          const k=start+i*w+j;
          const z=columns.readBigUInt64LE(16*k) | (columns.readBigUInt64LE(16*k+8)<<64n);
          if(choices) v=(v<<1n)|BigInt(bit(choices,k));
          t=((t<<1n)&(Q-1n))^(t>>127n?135n:0n)^z;
        }
        return {v,t};
      });
    },
    exhaust(){
      check(!closed&&offset===count,'unused fixed columns');
      closed=true;columns.fill(0);choices?.fill(0);
    }
  };
}
async function fixed(io,sender,count,delta,chunk=0){return require('../../registry.cjs').take(io,sender,count,delta,cursor);}
async function unused(io,sender,count,delta,chunk=0){
  const send=io.role===sender,holder=send?io.peer:io.role;
  check(['A','B'].includes(sender)&&Number.isSafeInteger(count)&&count>0&&count<=900000&&
    Number.isSafeInteger(chunk)&&chunk>=0,'fixed size');
  check(send?typeof delta==='bigint'&&delta>=0n&&delta<Q:delta===undefined,'fixed key');
  check(/^[0-9a-f]{64}$/.test(io.sid)&&io.phase===1,'fixed session');
  const prefix='fixed/'+sender+'/'+chunk+'/';
  const domain='ScalePSI36/W/old/'+io.sid+'/'+prefix+count+'/';
  const width=Math.ceil(count/8)+16;
  const key=send?encode([delta]):null,choices=send?null:random(width);
  const columns=Buffer.alloc(128*width);
  let ok=false;
  try{
    const rows=await baseRows(io,sender,key,width,prefix,domain);
    for(let g=0;g<4;g++){
      const packet=send?null:Buffer.alloc(32*width);
      if(!send) for(let j=0;j<32;j++){
        const [a,b]=rows[32*g+j];
        for(let i=0;i<width;i++) packet[j*width+i]=a[i]^b[i]^choices[i];
      }
      const wire=await io.frame(prefix+'U'+g,holder,32*width,packet);
      for(let j=0;j<32;j++){
        const index=32*g+j,row=send?rows[index]:rows[index][0];
        if(send&&bit(key,index)) for(let i=0;i<width;i++) row[i]^=wire[j*width+i];
        for(let i=0;i<8*width;i++) columns[16*i+(index>>3)]|=bit(row,i)<<(index&7);
        row.fill(0);
        if(!send) rows[index][1].fill(0);
      }
    }
    const seed=await io.frame(prefix+'challenge',sender,32,send?random(32):null);
    const weights=shake(domain+'check/',seed,16*(8*width-128));
    const z=grouped(columns,choices,weights);
    const proof=await io.frame(prefix+'proof',holder,32,send?null:encode(z));
    if(send){
      const [x,t]=decode(proof,2);
      check((t^mul(delta,x))===z[1],'fixed consistency');
    }
    await io.agree(prefix+'accepted');
    const result=cursor(columns,choices,count);
    ok=true;
    return result;
  }finally{
    key?.fill(0);
    if(!ok){columns.fill(0);choices?.fill(0);}
  }
}
const oldLine=label=>/^old\/[AB]\/(field|bit|key127)$/.test(label);
async function generate(io,n,key,omega){
  const plan=recipe(n),fixedPools={},rot={},local={},raw={};
  for(const sender of ['A','B']){
    const counts=[0,0];
    for(const x of plan) if(sender===x.sender)
      counts[Number(oldLine(x.label))]+=x.count*(x.width||1);
    rot[sender]=await extend(io,sender,counts[0]);
    fixedPools[sender]=await fixed(io,sender,counts[1],io.role===sender?key:undefined);
  }
  for(const {label,sender,count,width} of plan){
    if(oldLine(label)){
      local[label]=bank(fixedPools[sender].take(count,width));
    }else if(!width){
      raw[label]=rot[sender].take(count);
    }else{
      const auth=/^new\/[AB]\//.test(label);
      check(auth||/^(tree0|(old|new)\/(alpha|beta))$/.test(label),'unknown port');
      const delta=io.role!==sender?undefined:auth?omega:decode(random(16),1)[0];
      const rows=await correlated(io,rot[sender],sender,label,count,width,delta);
      if(auth) local[label]=bank(rows);
      else raw[label]={rows,delta};
    }
  }
  for(const p of ['A','B']){fixedPools[p].exhaust();rot[p].exhaust();}
  return {
    lines:(id,p,space,m)=>local[id+'/'+p+'/'+space].take(m),
    port(label){
      check(Object.hasOwn(raw,label),'spent port');
      const x=raw[label];delete raw[label];return x;
    },
    exhaust(){
      for(const b of Object.values(local)) b.exhaust();
      check(!Object.keys(raw).length,'unused port');
    }
  };
}
module.exports={cursor,fixed,generate};
