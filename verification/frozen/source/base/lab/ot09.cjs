'use strict';
// Experimental random OT. P-256 point multiplication and randomness are native.
// Public point addition and the extension are variable-time research code.
const crypto=require('node:crypto');
const {vec,encode,decode,mul}=require('./field02.cjs');
const {requireOK:check}=require('./config05.cjs');
const {bit,size}=require('./pool05.cjs');
const curve='prime256v1',P=0xffffffff00000001000000000000000000000000ffffffffffffffffffffffffn;
const mod=v=>(v%P+P)%P;
const big=b=>BigInt('0x'+b.toString('hex'));
const be=x=>Buffer.from(x.toString(16).padStart(64,'0'),'hex');
function point(b){
  check(b.length===33&&(b[0]===2||b[0]===3),'OT point');
  let raw;
  try{raw=crypto.ECDH.convertKey(b,curve,undefined,undefined,'uncompressed');}
  catch{throw Error('OT point');}
  check(raw.length===65&&raw[0]===4&&raw.subarray(1,33).equals(b.subarray(1))&&
    (raw[64]&1)===(b[0]&1),'OT point');
  return [big(raw.subarray(1,33)),big(raw.subarray(33))];
}
function combine(a,b,sign){
  const [x,y]=point(a),[u,v]=point(b);
  // Reject equal abscissas, including the exceptional infinity case.
  check(x!==u,'OT point');
  let l=P,r=mod(u-x),s=0n,t=1n;
  while(r){
    const q=l/r;
    [l,r]=[r,l-q*r];[s,t]=[t,s-q*t];
  }
  const slope=mod((sign*v-y)*s),X=mod(slope*slope-x-u);
  const Y=mod(slope*(x-X)-y);
  return Buffer.concat([Buffer.of(2+Number(Y&1n)),be(X)]);
}
const random=crypto.randomBytes;
function pair(){
  const k=crypto.createECDH(curve);
  return {pub:k.generateKeys(undefined,'compressed'),k};
}
const xof=(label,data,n)=>crypto.createHash('shake256',{outputLength:n}).update(label).update(data).digest();
const read=(b,i)=>b.readBigUInt64LE(16*i)|(b.readBigUInt64LE(16*i+8)<<64n);
function transpose(rows,w){
  const out=Buffer.alloc(w*128);
  for(let j=0;j<128;j++){
    const r=rows[j];
    for(let i=0;i<w*8;i++)out[i*16+(j>>3)]|=bit(r,i)<<(j&7);
  }
  return out;
}
// Direction names denote the extended sender. It chooses the base branches.
// S=aG, R=bG+cS. Branch secrets are x(aR), x(a(R-S)) and x(bS).
async function base(io,sender,domain,s,w){
  const choose=io.role===sender,peer=choose?io.peer:io.role;
  const keys=vec(128,pair),prefix='base/'+sender;
  const S=await io.frame(prefix+'/S',peer,128*33,choose?null:Buffer.concat(keys.map(x=>x.pub)));
  const slice=(buf,i)=>buf.subarray(i*33,i*33+33);
  const replies=choose?Buffer.concat(keys.map(({pub},i)=>{
    const shifted=combine(pub,slice(S,i),1n);
    return bit(s,i)?shifted:pub;
  })):null;
  const R=await io.frame(prefix+'/R',sender,128*33,replies);
  const rows=keys.map(({k},i)=>{
    const A=slice(S,i),B=slice(R,i);
    const derive=(c,p)=>xof(domain+'/row/'+i+'/'+c+'/',Buffer.concat([A,B,k.computeSecret(p)]),w);
    if(choose)return derive(bit(s,i),A);
    const other=combine(B,A,-1n);
    return [derive(0,B),derive(1,other)];
  });
  return rows;
}
// Test the column identity Q_i = T_i + s*c_i with one post-matrix
// challenge. The 128 extra choices mask the linear form with a full basis.
// No tail or byte-padding column is handed out as a usable OT.
function fold(columns,choices,weights){
  const m=weights.length/16;
  let X=0n,T=0n;
  for(let i=0;i<m+128;i++){
    const a=i<m?read(weights,i):1n<<BigInt(i-m);
    if(choices&&bit(choices,i))X^=a;
    T^=mul(read(columns,i),a);
  }
  return [X,T];
}
async function extend(io,sender,count){
  check(Number.isSafeInteger(count)&&count>0&&count<=900000,'OT size');
  const send=io.role===sender,receiver=send?io.peer:io.role;
  const prefix='ext/'+sender,domain='SP06/'+io.sid+'/'+prefix+'/'+count;
  const w=size(count)+16,s=send?random(16):null,choices=send?null:random(w);
  const keys=await base(io,sender,domain,s,w);
  const rows=[];
  for(let g=0;g<4;g++){
    const u=send?null:Buffer.alloc(32*w);
    if(!send)for(let j=0;j<32;j++){
      const [a,b]=keys[32*g+j];
      rows.push(a);
      for(let i=0;i<w;i++)u[j*w+i]=a[i]^b[i]^choices[i];
    }
    const matrix=await io.frame(prefix+'/U'+g,receiver,32*w,u);
    if(send)for(let j=0;j<32;j++){
      const at=32*g+j,row=keys[at];
      if(bit(s,at))for(let i=0;i<w;i++)row[i]^=matrix[j*w+i];
      rows.push(row);
    }
  }
  const columns=transpose(rows,w);
  const seed=await io.frame(prefix+'/challenge',sender,32,send?random(32):null);
  const weights=xof(domain+'/check/',seed,16*(w*8-128));
  const z=io.fold09(sender,columns,choices,weights);
  const reply=await io.frame(prefix+'/proof',receiver,32,send?null:encode(z));
  if(send){
    const [x,t]=decode(reply,2);
    check((t^mul(x,read(s,0)))===z[1],'OT consistency');
  }
  await io.agree(prefix+'/accepted');
  const block=Buffer.alloc(52);
  crypto.hash('sha256',domain+'/ROT/','buffer').copy(block);
  const a=Buffer.alloc(count*16),b=send?Buffer.alloc(count*16):null;
  for(let i=0;i<count;i++){
    block.writeUInt32LE(i,32);
    columns.copy(block,36,16*i,16*i+16);
    crypto.hash('sha256',block,'buffer').copy(a,16*i,0,16);
    if(send){
      for(let j=0;j<16;j++)block[36+j]^=s[j];
      crypto.hash('sha256',block,'buffer').copy(b,16*i,0,16);
    }
  }
  let cursor=0;
  function take(n){
    check(Number.isSafeInteger(n)&&n>0&&n+cursor<=count,'OT cursor');
    const start=cursor;
    cursor+=n;
    const first=vec(n,i=>read(a,start+i));
    return send?{first,second:vec(n,i=>read(b,start+i))}:
      {picked:first,choice:vec(n,i=>bit(choices,start+i))};
  }
  return {take,exhaust(){check(cursor===count,'unused OT');a.fill(0);b?.fill(0);choices?.fill(0);}};
}
// One fresh ROT per bit. Only the sender holds delta. Never send r or
// the two branch pads. For width>1, fold by the polynomial basis.
async function correlated(io,ot,sender,label,count,width,delta){
  const send=io.role===sender;
  check([1,127,128].includes(width)&&(send?typeof delta==='bigint':delta===undefined),'COT shape');
  const n=count*width,p=ot.take(n);
  const adjust=send?encode(p.first.map((a,i)=>a^p.second[i]^delta)):null;
  const wire=await io.frame('cot/'+label,sender,16*n,adjust);
  const words=send?p.first:p.picked.map((a,i)=>p.choice[i]?a^read(wire,i):a);
  return vec(count,i=>{
    let v=0n,t=0n;
    for(let j=width-1;j>=0;j--){
      const k=i*width+j;
      if(!send)v=(v<<1n)|BigInt(p.choice[k]);
      t=((t<<1n)&((1n<<128n)-1n))^(t>>127n?135n:0n)^words[k];
    }
    return {v,t}; // holder (r,m) or verifier (0,K)
  });
}
module.exports={extend,correlated,combine,fold};
