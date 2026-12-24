'use strict';
// Experimental F2 -> GF(2^128) correlations. The 8 planes of each
// punctured tree share one input bit. No reinterpretation of field pads.
const {randomBytes,createHash,timingSafeEqual}=require('node:crypto');
const {encode,decode,mul,vec,Q}=require('../base/lab/field02.cjs');
const {bit}=require('../base/lab/pool05.cjs');
const {requireOK:check}=require('../base/lab/config05.cjs');
const {fixed}=require('./fixed01.cjs');
const {scoped}=require('./vole02.cjs');
const {bank}=require('../base/lab/ports09.cjs');
const cap=655360,tail=24,trial=16;
const peer=p=>p==='A'?'B':'A';
const hash=(addr,data)=>createHash('sha256').update(addr).update(data).digest();
const shake=(addr,data,n)=>createHash('shake256',{outputLength:n}).update(addr).update(data).digest();
const word=()=>decode(randomBytes(16),1)[0];
const started=new WeakMap();
function claim(io,id){
  const used=started.get(io)??new Set();
  check(io.phase===1&&/^[0-9a-f]{64}$/.test(io.sid)&&!used.has(id),'bit session');
  used.add(id);started.set(io,used);
}
function xor(a,b){
  check(a.length===b.length,'plane width');
  let i=0;
  if(!((a.byteOffset|b.byteOffset)&3)){
    const x=new Uint32Array(a.buffer,a.byteOffset,a.length>>2);
    const y=new Uint32Array(b.buffer,b.byteOffset,x.length);
    for(let j=0;j<x.length;j++)x[j]^=y[j];
    i=x.length*4;
  }
  for(;i<a.length;i++)a[i]^=b[i];
  return a;
}
// The sibling of the missing prefix at each level is obtained from the
// selected COT branch and the sum of the corresponding known children.
function tree(addr,rows,delta,path,size){
  const depth=rows.length;
  check(depth>=8&&depth<=13&&path.length===16*(depth-1),'tree depth');
  const H=delta!==undefined;
  const digit=j=>H?0:1-Number(rows[j].v);
  let hole=digit(0),nodes=Array(2);
  if(H)nodes=[rows[0].t,rows[0].t^delta];else nodes[1-hole]=rows[0].t;
  for(let j=1;j<depth;j++){
    const width=1<<j,next=Array(2*width);
    let a=rows[j].t;
    for(let i=0;i<width;i++)if(H||i!==hole){
      const v=hash(addr+'node/'+(width+i)+'/',encode([nodes[i]]));
      next[2*i]=v.readBigUInt64LE()|(v.readBigUInt64LE(8)<<64n);
      next[2*i+1]=next[2*i]^nodes[i];
      a^=next[2*i+(H?0:1-digit(j))];
    }
    hole=hole*2+digit(j);
    const part=path.subarray(16*(j-1),16*j);
    if(H)encode([a]).copy(part);else next[hole^1]=a^decode(part,1)[0];
    nodes=next;
  }
  const r=Buffer.alloc(size),s=vec(depth,()=>Buffer.alloc(size));
  for(let i=0;i<1<<depth;i++)if(H||i!==hole){
    const leaf=shake(addr+'leaf/'+i+'/',encode([nodes[i]]),size);
    xor(r,leaf);
    for(let p=0;p<depth;p++)if(i&(1<<p))xor(s[p],leaf);
  }
  return {r,s,hole};
}
// L(x) = tail XOR binary matrix times the body, shared by every plane.
// Build one 256-entry table at a time, using the 8 columns of a byte.
function fold(planes,coins){
  const body=planes[0].length-tail,words=tail/4;
  check(body>0&&coins.length===body*8*tail&&planes.every(p=>p.length===body+tail),'fold size');
  const out=Buffer.concat(planes.map(p=>p.subarray(body)));
  const tab=new Uint32Array(256*words);
  for(let j=0;j<body;j++){
    for(let i=0;i<8;i++)for(let w=0;w<words;w++){
      const col=coins.readUInt32LE((8*j+i)*tail+4*w);
      for(let k=0;k<1<<i;k++)tab[((1<<i)+k)*words+w]=tab[k*words+w]^col;
    }
    for(let p=0;p<planes.length;p++){
      const offset=words*planes[p][j];
      for(let w=0;w<words;w++){
        const j0=p*tail+4*w;
        out.writeUInt32LE((out.readUInt32LE(j0)^tab[offset+w])>>>0,j0);
      }
    }
  }
  return out;
}
function verifyFold(packet,expected,holes){
  check(packet.length===expected.length+tail&&expected.length===holes.length*8*tail,'fold length');
  for(let j=0;j<holes.length*8;j++)for(let p=0;p<tail;p++){
    const z=bit(holes,j)?packet[p]:0;
    check((packet[tail+j*tail+p]^z)===expected[j*tail+p],'bit fold');
  }
}
// Byte table implements sum u_g * M_g directly from 128g binary planes.
function project(planes,u){
  const tables=vec(16*u.length,j=>{
    const row=[0n];
    for(let p=0;p<8;p++){
      const a=mul(u[j>>4],1n<<BigInt(8*(j%16)+p));
      for(let i=0;i<1<<p;i++)row.push(row[i]^a);
    }
    return row;
  });
  return i=>{
    let v=0n;
    for(let j=0;j<tables.length;j++){
      let x=0;
      for(let p=7;p>=0;p--)x=2*x+bit(planes[8*j+p],i);
      v^=tables[j][x];
    }
    return v;
  };
}
function lift(rows){
  check(rows.length>0&&rows.length<=128,'lift width');
  let v=0n,t=0n;
  for(let i=0;i<rows.length;i++){
    const w=rows[i];
    check((w.v===0n||w.v===1n)&&typeof w.t==='bigint'&&w.t>=0n&&w.t<Q,'nonbit');
    v|=w.v<<BigInt(i);t^=mul(1n<<BigInt(i),w.t);
  }
  return {v,t};
}
function depths(t){
  check(Number.isInteger(t)&&t>=10&&t<=16,'trees per group');
  return vec(t,j=>Math.floor(128/t)+Number(j<128%t));
}
async function block(io,H,k,n,g,id,fault,t=16){
  const V=peer(H),mine=io.role===H,T=t*g,bytes=Math.ceil(n/8),size=bytes+trial+tail;
  const widths=depths(t),paths=16*(128*g-T);
  const addr='ScalePSI36/bit/'+io.sid+'/'+id+n+'/';
  const frame=(name,p,len,x)=>io.frame(id+name,p,len,io.role===p?x:null);
  const delta=mine?word():undefined;
  const raw=await fixed(scoped(io,id+'tree'),H,128*g,delta);
  const ref=await fixed(scoped(io,id+'anchor'),V,128,mine?undefined:k);
  const rows=raw.take(128*g,1),[anchor]=ref.take(1,128);
  raw.exhaust();ref.exhaust();
  const length=paths+(T-1)*size,holes=Buffer.alloc(16*g),planes=[];
  let bits;
  function compute(packet){
    for(let j=0;j<T;j++){
      const at=planes.length,d=widths[j%t],offset=16*(at-j);
      const {r,s,hole}=tree(addr+j+'/',rows.slice(at,at+d),delta,packet.subarray(offset,offset+16*(d-1)),size);
      const start=paths+(j-1)*size;
      if(mine){
        if(j===0)bits=r;
        else xor(r,bits).copy(packet,start);
      }else{
        if(j>0)xor(r,packet.subarray(start,start+size));
        for(let p=0;p<d;p++)if(hole&(1<<p)){
          holes[(at+p)>>3]|=1<<((at+p)&7);
          xor(s[p],r);
        }
      }
      planes.push(...s);
    }
  }
  const packet=mine?Buffer.alloc(length):null;
  if(mine)compute(packet);
  if(mine&&fault==='path')packet[0]^=1;
  const wire=await frame('path',H,length,packet);
  if(!mine)compute(wire);
  const seed=await frame('seed',V,32,mine?null:randomBytes(32));
  const coins=shake(addr+'fold/',seed,8*tail*(size-tail));
  const sums=fold(mine?[bits,...planes]:planes,coins);
  if(mine&&fault==='fold')sums[tail]^=1;
  const proof=await frame('fold',H,tail*(1+128*g),sums);
  if(!mine)verifyFold(proof,sums,holes);
  let message;
  if(!mine){
    const u=[1n,...decode(randomBytes(16*(g-1)),g-1)];
    const b=decode(holes,g).reduce((z,x,i)=>z^mul(x,u[i]),0n);
    message=encode([...u.slice(1),b^k^BigInt(fault==='e')]);
  }
  const mix=decode(await frame('mix',V,16*g,message),g),e=mix.pop();
  const tag=project(planes,[1n,...mix]);
  function line(i){
    const v=mine?BigInt(bit(bits,i)):0n;
    return {v,t:tag(i)^(v?e:0n)};
  }
  // Sacrifice a full 128 independent bits, never a single binary check.
  const test=lift(vec(128,i=>line(8*bytes+i)));
  const [d]=decode(await frame('d',H,16,encode([test.v^anchor.v^BigInt(fault==='d')])),1);
  const y=test.t^anchor.t^(mine?0n:mul(k,d));
  const mac=hash(addr+'match/',encode([...mix,e,d,y]));
  if(mine&&fault==='digest')mac[0]^=1;
  const sent=await frame('digest',H,32,mac);
  if(!mine)check(timingSafeEqual(sent,mac),'bit anchor');
  const answer=await frame('answer',V,16,encode([y^BigInt(fault==='answer')]));
  check(decode(answer,1)[0]===y,'bit answer');
  return vec(n,line);
}
async function bits(io,domain,H,key,n,g=2,limit=cap,fault=''){
  check(['old','new','orbit'].includes(domain)&&['A','B'].includes(H)&&[2,3].includes(g)&&
    Number.isSafeInteger(n)&&n>0&&Number.isSafeInteger(limit)&&limit>0&&limit<=cap,'bit plan');
  check(io.role===H?key===undefined:typeof key==='bigint'&&key>=0n&&key<Q,'bit key');
  const prefix='b4/'+domain+'/'+H+'/';
  claim(io,prefix);
  const out=[];
  for(let j=0;j*limit<n;j++){
    const a=await block(io,H,key,Math.min(limit,n-j*limit),g,prefix+g+'/'+j+'/',fault);
    for(const x of a)out.push(x);
  }
  return bank(out);
}
// Original tree port only. A holds both branches. Fresh difference per bucket.
async function rawTree(io,D,bucket){
  check(Number.isInteger(D)&&D>0&&D<=256&&Number.isSafeInteger(bucket)&&bucket>=0,'tree address');
  const id='tree4/'+bucket;
  claim(io,id);
  const delta=io.role==='A'?word():undefined;
  const p=await fixed(scoped(io,id),'A',248*D,delta);
  const rows=p.take(248*D,1);p.exhaust();
  return {rows,delta};
}
// Internal to the round 06 ROT converter. Its single-group result is
// unsuitable for authentication, long VOLE or a public COT port.
async function rotSource06(io,k,n,g,fault=''){
  check([1,2,3].includes(g)&&Number.isSafeInteger(n)&&n>0&&n<=cap,'ROT plan');
  check(io.role==='B'?k===undefined:typeof k==='bigint'&&k>=0n&&k<Q,'ROT key');
  claim(io,'rot06');
  return block(io,'B',k,n,g,'b4/rot/B/'+g+'/0/',fault);
}
async function filteredBits(io,H,k,n,g,t){
  check(['A','B'].includes(H)&&[1,2].includes(g)&&Number.isSafeInteger(n)&&n>0&&n<=cap,'filtered bit plan');
  check(io.role===H?k===undefined:typeof k==='bigint'&&k>=0n&&k<Q,'filtered bit key');
  claim(io,'filtered09');
  return block(io,H,k,n,g,'b9/'+H+'/'+g+'/'+t+'/',null,t);
}
module.exports={bits,rawTree,lift,fold,verifyFold,project,cap,tail,trial,rotSource06,filteredBits,depths};
