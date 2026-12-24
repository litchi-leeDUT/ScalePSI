'use strict';
// Adapted from base/lab/ports09.cjs. Split column count n from the
// number of data rows. Keep the same hash addresses and 31 tree layout.
const crypto=require('node:crypto');
const {encode,decode,vec}=require('../../base/lab/field02.cjs');
const {requireOK:check}=require('../../base/lab/config05.cjs');
function treeHash(sid,id){
  const b=Buffer.alloc(52);
  crypto.hash('sha256','SP06/'+sid+'/tree0/'+id+'/','buffer').copy(b);
  return (tag,x)=>{
    b.writeUInt32LE(tag,32);
    b.writeBigUInt64LE(BigInt.asUintN(64,x),36);b.writeBigUInt64LE(x>>64n,44);
    const d=crypto.hash('sha256',b,'buffer');
    return d.readBigUInt64LE()|(d.readBigUInt64LE(8)<<64n);
  };
}
// Sender expands the full tree. Receiver only visits known nodes.
function puncture(C,hash,h,rows,delta,addr,packet){
  const A=delta!==undefined,bitAt=j=>(addr>>(7-j))&1;
  const q=j=>rows[j].t^(A&&bitAt(j)?delta:0n);
  const words=A?[]:decode(packet,7);
  let nodes=[],hole=bitAt(0);
  if(A)nodes=[q(0),q(0)^delta];else nodes[1-hole]=q(0);
  for(let j=1;j<8;j++){
    const width=1<<j,next=Array(2*width);
    let w=q(j);
    for(let i=0;i<width;i++){
      if(!A&&i===hole)continue;
      const l=hash(width+i,nodes[i]);
      next[2*i]=l;next[2*i+1]=l^nodes[i];
      w^=A?l:next[2*i+1-bitAt(j)];
    }
    hole=hole*2+bitAt(j);
    if(A)words.push(w);else next[hole^1]=w^words[j-1];
    nodes=next;
  }
  if(A)encode(words).copy(packet);
  const plain=Buffer.alloc(h),weight=Buffer.alloc(h);
  for(let i=0;i<256;i++){
    if(!A&&i===hole)continue;
    for(let k=0;k*16<h;k++){
      const leaf=encode([hash(512+16*i+k,nodes[i])]);
      for(let j=0;j<16&&16*k+j<h;j++){
        const at=16*k+j;
        plain[at]^=leaf[j];weight[at]^=C.times(i,leaf[j]);
      }
    }
  }
  return {plain,weight};
}
async function trees(io,C,n,{rows,delta},capacity){
  const A=io.role==='A',h=capacity+2,stride=31*112+15*h,packet=Buffer.alloc(n*stride);
  check(Number.isInteger(capacity)&&capacity>0&&capacity<=65&&n>0&&n<=229,'rectangular tree');
  const swap=Buffer.alloc(15*n),left=[],right=[],shares=[],choices=[];
  check(rows.length===248*n&&A===(delta!==undefined),'tree shape');
  if(!A)for(let j=0;j<n;j++){
    const r=vec(31,i=>vec(8,k=>1-Number(rows[(31*j+i)*8+k].v)).reduce((x,v)=>2*x+v,0));
    right.push(C.from(r.slice(0,16)));
    const c=C.extend(r.slice(0,16));
    choices.push(c);
    for(let i=16;i<31;i++)swap[15*j+i-16]=r[i]^c[i];
  }
  const sigma=await io.frame('tree0/swap','B',swap.length,swap);
  function compute(data){
    for(let j=0;j<n;j++){
      const base=j*stride;
      const trees=vec(31,i=>{
        const id=j*31+i,addr=A?(i<16?0:sigma[15*j+i-16]):choices[j][i];
        return puncture(C,treeHash(io.sid,id),h,rows.slice(8*id,8*id+8),delta,addr,
          data.subarray(base+112*i,base+112*(i+1)));
      });
      for(let r=0;r<h;r++){
        const v=trees.map(x=>x.plain[r]);
        if(A){
          left.push(C.from(v.slice(0,16)));
          const x=C.extend(v.slice(0,16));
          for(let i=16;i<31;i++)data[base+31*112+h*(i-16)+r]=x[i]^v[i];
        }
        shares.push(C.join(trees.map((x,i)=>{
          if(A)return x.weight[r];
          const d=i<16?0:data[base+31*112+h*(i-16)+r];
          return x.weight[r]^C.times(choices[j][i],v[i]^d);
        })));
      }
    }
  }
  if(A)compute(packet);
  const wire=await io.frame('tree0/path','A',packet.length,packet);
  if(!A)compute(wire);
  return {left,right,shares};
}

module.exports={trees};
