'use strict';
// Stable domain label || decimal index || "/" || LE128(seed), identical to v36.
// One-shot hashing uses Node's normal provider. No new cryptographic primitive.
const {hash}=require('node:crypto');
const check=require('node:assert/strict');
function oracle(prefix,length){
  const base=Buffer.from(prefix);
  const ins=Array.from({length:6},(_,digits)=>{
    const b=Buffer.alloc(base.length+digits+17);
    base.copy(b);b[base.length+digits]=47;return b;
  });
  const opt={outputLength:length,outputEncoding:'buffer'};
  return (i,x)=>{
    const s=String(i),b=ins[s.length],j=b.length-16;
    if(typeof x!=='bigint'||x<0n||x>>128n)throw Error('seed range');
    for(let k=0;k<s.length;k++)b[base.length+k]=s.charCodeAt(k);
    b.writeBigUInt64LE(BigInt.asUintN(64,x),j);
    b.writeBigUInt64LE(x>>64n,j+8);
    return length===undefined?hash('sha256',b,'buffer'):hash('shake256',b,opt);
  };
}
const asWord=x=>x.readBigUInt64LE()|(x.readBigUInt64LE(8)<<64n);
function xor(a,b){
  const n=a.length;
  let j=0;
  if(!((a.byteOffset|b.byteOffset)&3)){
    const p=new Uint32Array(a.buffer,a.byteOffset,n>>>2);
    const q=new Uint32Array(b.buffer,b.byteOffset,n>>>2);
    for(let i=0;i<p.length;i++)p[i]^=q[i];
    j=p.length*4;
  }
  for(;j<n;j++)a[j]^=b[j];
}
// At each merge, the right half has bit p set and the left half has it clear.
function reduce(depth,hole,full,size,nodes,addr){
  const planes=Array.from({length:depth},()=>Buffer.alloc(size));
  const bins=Array(depth+1),leaf=oracle(addr+'leaf/',size);
  for(let i=0;i<(1<<depth);i++){
    const data=full||i!==hole?leaf(i,nodes[i]):Buffer.alloc(size);
    let p=0;
    for(;i&(1<<p);p++){
      xor(planes[p],data);
      xor(data,bins[p]);
    }
    bins[p]=data;
  }
  return {r:bins[depth],s:planes,hole};
}
function fold(planes,coins){
  const tail=24,body=planes[0].length-tail,count=planes.length;
  check(body>0&&coins.length===body*8*tail&&planes.every(p=>p.length===body+tail),'fold size');
  const out=Buffer.concat(planes.map(p=>p.subarray(body)));
  const acc=new Uint32Array(out.buffer,out.byteOffset,out.length/4);
  const tab=new Uint32Array(256*6);
  for(let j=0;j<body;j++){
    for(let i=0;i<8;i++){
      const at=(8*j+i)*tail;
      const a=coins.readUInt32LE(at),b=coins.readUInt32LE(at+4),c=coins.readUInt32LE(at+8);
      const d=coins.readUInt32LE(at+12),e=coins.readUInt32LE(at+16),f=coins.readUInt32LE(at+20);
      const base=6<<i;
      for(let k=0;k<base;k+=6){
        const z=base+k;tab[z]=tab[k]^a;tab[z+1]=tab[k+1]^b;tab[z+2]=tab[k+2]^c;
        tab[z+3]=tab[k+3]^d;tab[z+4]=tab[k+4]^e;tab[z+5]=tab[k+5]^f;
      }
    }
    for(let p=0;p<count;p++){
      const m=6*planes[p][j],z=6*p;
      acc[z]^=tab[m];acc[z+1]^=tab[m+1];acc[z+2]^=tab[m+2];
      acc[z+3]^=tab[m+3];acc[z+4]^=tab[m+4];acc[z+5]^=tab[m+5];
    }
  }
  return out;
}
check.equal(require('os').endianness(),'LE');
check.equal(hash('shake256',Buffer.alloc(0),{outputLength:137,outputEncoding:'buffer'}).length,137);
module.exports={oracle,asWord,reduce,fold};
