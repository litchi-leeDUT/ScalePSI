'use strict';
// Same two field elements as ot06.fold. Only public challenge digits select
// buckets. No table is indexed by the local columns or choice bits.
const {requireOK:check}=require('./config05.cjs');
const mask128=(1n<<128n)-1n;
function reduce(p){
  // deg(p) <= 254. One substitution leaves degree <= 133, two <= 127.
  for(let j=0;j<2;j++){
    const h=p>>128n;
    p=(p&mask128)^h^(h<<1n)^(h<<2n)^(h<<7n);
  }
  return p;
}
function word(a,j){
  return BigInt(a[j])|(BigInt(a[j+1])<<32n)|
    (BigInt(a[j+2])<<64n)|(BigInt(a[j+3])<<96n);
}
function grouped(columns,choices,weights){
  check(Buffer.isBuffer(weights)&&weights.length%128===0&&
    Buffer.isBuffer(columns)&&columns.length===weights.length+2048,'fold columns');
  const m=weights.length/16;
  check(choices===null||(Buffer.isBuffer(choices)&&choices.length===m/8+16),'fold choices');
  // 32 positions x 16 possible nibbles x 4 little-endian uint32 words.
  const bins=new Uint32Array(32*16*4),x=new Uint32Array(4);
  try{
    for(let i=0;i<m;i++){
      const off=i*16;
      const a=columns.readUInt32LE(off),b=columns.readUInt32LE(off+4);
      const c=columns.readUInt32LE(off+8),d=columns.readUInt32LE(off+12);
      for(let j=0;j<16;j++){
        const v=weights[off+j];
        const lo=128*j+4*(v&15),hi=128*j+64+4*(v>>>4);
        bins[lo]^=a;bins[lo+1]^=b;bins[lo+2]^=c;bins[lo+3]^=d;
        bins[hi]^=a;bins[hi+1]^=b;bins[hi+2]^=c;bins[hi+3]^=d;
      }
      if(choices){
        const take=-((choices[i>>>3]>>>(i&7))&1);
        for(let k=0;k<4;k++)x[k]^=take&weights.readUInt32LE(off+4*k);
      }
    }
    let p=0n;
    for(let j=0;j<32;j++){
      for(let v=1;v<16;v++){
        const sum=word(bins,64*j+4*v);
        for(let k=0;k<4;k++)if(v&(1<<k))p^=sum<<BigInt(4*j+k);
      }
    }
    // These columns follow all byte-alignment padding. Coefficient i is X^i.
    for(let i=0;i<128;i++){
      const at=16*(m+i);
      const t=columns.readBigUInt64LE(at)|(columns.readBigUInt64LE(at+8)<<64n);
      p^=t<<BigInt(i);
    }
    if(choices)for(let k=0;k<4;k++)x[k]^=choices.readUInt32LE(m/8+4*k);
    return [word(x,0),reduce(p)];
  }finally{
    bins.fill(0);x.fill(0);
  }
}
module.exports={grouped};
