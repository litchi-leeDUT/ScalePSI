'use strict';
// Deterministic, in-memory functional checks of Tensor.cs and Tree.cs.
// All parties' data coexist here. These are not generators for a protocol.
const assert = require('node:assert/strict');
const {createHash,createCipheriv}=require('node:crypto');
const {Q,vec,mul,pow,sum,at,encode,decode}=require('./field02.cjs');
const sha=b=>createHash('sha256').update(b).digest();
const xor=xs=>xs.reduce((a,b)=>a^b,0);
const bits=(x,n)=>vec(n,j=>(x>>j)&1);
const pack=xs=>xs.reduce((a,b,j)=>a|(b<<j),0);
const top=x=>31-Math.clz32(x);
function byteCode() {
  // Match the norm and coordinate basis, but use log tables, not 65536 F products.
  let theta;
  for(let i=2;i<256;i++){
    const p=pow(BigInt(i),(Q-1n)/255n);
    if([3,5,17].every(r=>pow(p,255/r)!==1n)) { theta=p;break; }
  }
  assert(theta && pow(theta,255)===1n);
  const basis=vec(8,i=>pow(theta,i));
  const E=vec(256,i=>sum(bits(i,8).map((b,j)=>b?basis[j]:0n)));
  const id=new Map(E.map((v,i)=>[v,i]));
  assert.equal(id.size,256);
  const log=[],exp=[];
  for(let x=1n,i=0;i<255;i++,x=mul(x,theta)) log[exp[i]=id.get(x)]=i;
  assert.equal(new Set(exp).size,255);
  const times=(x,y)=>x&&y?exp[(log[x]+log[y])%255]:0;
  // Lagrange weights over E for the 15 redundant coordinates, over F for combining.
  function weight(n,i,t) {
    let a=1n,b=1;
    for(let j=0;j<n;j++) if(i!==j){a=mul(a,t^E[j]);b=times(b,i^j);}
    return mul(a,E[exp[(255-log[b])%255]]);
  }
  const weights=vec(31,j=>vec(16,i=>id.get(weight(16,i,E[j]))));
  const extend=x=>weights.map(row=>xor(row.map((k,j)=>times(k,x[j]))));
  function combine(n) {
    const table=vec(n,i=>{
      const c=weight(n,i,2n);
      return E.map(x=>mul(c,x));
    });
    return x=>sum(table.map((row,i)=>row[x[i]]));
  }
  const from=combine(16),join=combine(31);
  // 4 evaluations, infinity and a degree-two residue over F4. Reorder the
  // 24 rows by independent Gaussian elimination, retaining the systematic 8.
  const u=pow(theta,85),v=pow(theta,17),small=[0n,1n,u,u^1n];
  const digit=new Map(vec(16,j=>[small[j&3]^mul(v,small[j>>2]),j]));
  const triple=x=>[x&1,(x>>1)&1,(x^(x>>1))&1];
  const code=[];
  for(let i=0;i<256;i++){
    const p=vec(4,j=>small[(i>>(2*j))&3]);
    const c=digit.get(at(p,v));
    code[id.get(at(p,theta))]=[...small.map(t=>digit.get(at(p,t))),i>>6,c&3,c>>2,(c&3)^(c>>2)].flatMap(triple);
  }
  const rows=vec(24,j=>pack(vec(8,i=>code[1<<i][j])));
  const pivots=[];
  let rank=0;
  for(let i=0;i<24;i++){
    let x=rows[i];
    while(x && pivots[top(x)]) x^=pivots[top(x)];
    if(x){pivots[top(x)]=x;[rows[rank],rows[i]]=[rows[i],rows[rank]];rank++;}
  }
  assert.equal(rank,8);
  const binary=vec(256,i=>pack(rows.map(r=>xor(bits(i&r,8)))));
  const reverse=[];
  binary.forEach((x,i)=>reverse[x&255]=i);
  assert.equal(new Set(reverse).size,256);
  // Solve via lowest set bit, checking consistency even in dependent rows.
  const equations=new Map();
  const reduce=(z,w=0,insert=false)=>{
    while(z){
      const lead=z&-z;
      if(!equations.has(lead)){
        if(insert) {equations.set(lead,[z,w]);return 0;}
        z^=lead;continue;
      }
      const [a,b]=equations.get(lead);z^=a;w^=b;
    }
    return w;
  };
  for(let x=1;x<256;x*=2) for(let y=1;y<256;y*=2)
    assert.equal(reduce(binary[x]&binary[y],times(x,y),true),0);
  const channels=x=>extend(x).flatMap(v=>bits(binary[v],24));
  const recover=x=>vec(16,j=>reverse[pack(x.slice(24*j,24*j+8))]);
  const project=x=>join(vec(31,j=>reduce(pack(x.slice(24*j,24*j+24)))));
  return {from,join,extend,times,binary,reduce,channels,recover,project};
}
function checkTensor(C) {
  for(let i=0;i<256;i++)for(let j=0;j<256;j++)
    assert.equal(C.reduce(C.binary[i]&C.binary[j]),C.times(i,j));
  const src=vec(128,i=>vec(16,j=>j===i>>3?1<<(i&7):0));
  const x=src.map(C.from), y=src.map(C.extend);
  const basis=new Map();
  for(let z of x) {
    while(z && basis.has(z&-z)) z^=basis.get(z&-z);
    if(z) basis.set(z&-z,z);
  }
  assert.equal(basis.size,128);
  for(let i=0;i<128;i++){
    assert.deepEqual(C.recover(C.channels(src[i])),src[i]);
    for(let j=0;j<128;j++)
      assert.equal(C.join(y[i].map((a,k)=>C.times(a,y[j][k]))),mul(x[i],x[j]));
  }
}
function twoRows(C,next,packet) {
  const raw=vec(744,()=>Number(next()&31n));
  const q=raw.map(x=>x&3),delta=raw.map(x=>(x&3)^((x>>2)&3));
  const c=raw.map(x=>x>>4),picked=q.map((x,i)=>x^c[i]*delta[i]);
  const [l,r,b]=[delta.map(x=>x&1),delta.map(x=>x>>1),c].map(C.recover);
  const [L,R,Y]=[l,r,b].map(C.channels);
  const d=Y.map((v,i)=>v^c[i]),e=L.map((v,i)=>v^(R[i]<<1)^delta[i]);
  const S=q.map((v,i)=>v^d[i]*delta[i]),T=picked.map((v,i)=>v^Y[i]*e[i]);
  let spare=0;
  for(let i=0;i<744;i++){
    if(i%24<8 && i<384) assert.equal(d[i]|e[i],0);
    else {
      if(packet){
        packet.d[spare>>3]|=d[i]<<(spare&7);
        packet.e[spare>>2]|=e[i]<<(2*(spare&3));
      }
      spare++;
    }
    // Inverses for the unobserved choices and branches.
    const dr=e[i]^L[i]^(R[i]<<1);
    assert.equal(picked[i]^dr*c[i],q[i]);
    assert.equal(c[i]^d[i],Y[i]);
    assert.equal(S[i]^T[i],(L[i]|(R[i]<<1))*Y[i]);
  }
  for(let j=0;j<2;j++){
    const proj=x=>C.project(x.map(v=>(v>>j)&1));
    assert.equal(proj(S)^proj(T),mul(C.from(j?r:l),C.from(b)));
  }
  return spare;
}

// Reproduce only the public test tape of Lab32.TypedTest.
function fixtureTape(label,length=4096) {
  const input=Buffer.alloc(16*length);
  for(let i=0;i<length;i++) input.writeBigUInt64LE(BigInt(i),16*i);
  const cipher=createCipheriv('aes-256-ecb',sha(label),null);
  cipher.setAutoPadding(false);
  const words=decode(Buffer.concat([cipher.update(input),cipher.final()]),length);
  let j=0;
  return ()=>{assert(j<words.length);return words[j++];};
}
function rotReplay(C) {
  const count=1024, words=2+count*62, next=fixtureTape('pre/3001',words);
  next();next();
  const choice=Buffer.alloc(77*count),adjust=Buffer.alloc(154*count);
  for(let j=0;j<count;j++){
    // Twelve five-bit draws per low 64-bit word. Discard the remaining four bits.
    let left=0,x;
    function draw(){
      if(!left){left=12;x=next();}
      const t=x&31n;x>>=5n;left--;return t;
    }
    assert.equal(twoRows(C,draw,{d:choice.subarray(77*j,77*(j+1)),
      e:adjust.subarray(154*j,154*(j+1))}),616);
    assert.equal(left,0);
  }
  return {count,idealROT:744*count,twoBytes:choice.length+adjust.length,
    hash:sha(Buffer.concat([choice,adjust])).toString('hex').toUpperCase()};
}
function tr32(session,id) {
  const block=Buffer.alloc(64);
  block.write('TR32');block.writeBigUInt64LE(BigInt(id),4);sha(session).copy(block,32);
  return (x,tag)=>{
    block.writeInt32LE(tag,12);
    block.writeBigUInt64LE(x&((1n<<64n)-1n),16);block.writeBigUInt64LE(x>>64n,24);
    const buf=sha(block);
    return buf.readBigUInt64LE()|(buf.readBigUInt64LE(8)<<64n);
  };
}
function puncture(C,hash,delta,raw,c,branches,h) {
  const bit=j=>(c>>(7-j))&1;
  const q=branches.map((z,j)=>z^(((raw^c)>>(7-j))&1?delta:0n));
  const picked=branches.map((z,j)=>z^((raw>>(7-j))&1?0n:delta));
  let full=[q[0],q[0]^delta],hole=bit(0),known=[];
  known[1-hole]=picked[0];
  const frames=[];
  function verify(){
    assert.equal(full[hole],delta^sum(known.filter(x=>x!==undefined)));
    full.forEach((x,i)=>{if(i!==hole)assert.equal(known[i],x);});
  }
  verify();
  for(let j=1;j<8;j++){
    const width=1<<j;
    const children=(x,i)=>{const a=hash(x,width+i);return [a,a^x];};
    const next=full.map(children);
    const frame=q[j]^sum(next.map(x=>x[0]));frames.push(frame);
    // Receiver expands only known nodes. Recover the other child of the hole.
    const row=[];
    let sibling=frame^picked[j];
    for(let i=0;i<width;i++)if(i!==hole) {
      const [a,b]=children(known[i],i);
      row[2*i]=a;row[2*i+1]=b;sibling^=row[2*i+1-bit(j)];
    }
    hole=2*hole+bit(j);row[hole^1]=sibling;
    known=row;full=next.flat();verify();
  }
  assert.equal(hole,c);
  const plain=Buffer.alloc(h),weight=Buffer.alloc(h),other=Buffer.alloc(h),partial=Buffer.alloc(h);
  for(let v=0;v<256;v++) for(let block=0;block*16<h;block++){
    const leaf=encode([hash(full[v],512+16*v+block)]);
    for(let r=0;r<16&&16*block+r<h;r++){
      const j=16*block+r,w=leaf[r],z=C.times(v,w);
      plain[j]^=w;weight[j]^=z;
      if(v!==hole){other[j]^=w;partial[j]^=z;}
    }
  }
  for(let j=0;j<h;j++) assert.equal(weight[j]^partial[j],C.times(c,plain[j]^other[j]));
  return {plain,weight,other,partial,packet:encode(frames)};
}
function typedReplay(C) {
  const coins=fixtureTape('v31/typed-check'),delta=coins();
  for(let c=0;c<256;c++)
    puncture(C,tr32('ScalePSI32/test/typed/tree/',c),delta,c,c,vec(8,coins),67);
  const next=fixtureTape('pre/936');
  next();next(); // Lab32 constructor's two key coordinates
  const difference=next(),h=66,frames=[];
  for(let j=0;j<4;j++){
    const raw=encode([next(),next()]),b=C.from(raw),choice=C.extend(raw);
    const trees=choice.map((c,i)=>puncture(C,tr32('ScalePSI32/fixture936n512/online/tree/',
      0x300000000+32*j+i),difference,raw[i],c,vec(8,next),h));
    const corr=Buffer.alloc(15*h);
    for(let r=0;r<h;r++){
      const sys=trees.slice(0,16).map(t=>t.plain[r]),x=C.extend(sys);
      const s=C.join(trees.map(t=>t.weight[r]));
      const t=C.join(trees.map((a,i)=>{
        const d=a.plain[r]^x[i];
        if(i>=16)corr[(i-16)*h+r]=d;
        else assert.equal(d,0);
        return a.partial[r]^C.times(choice[i],a.other[r]^d);
      }));
      assert.equal(s^t,mul(C.from(sys),b));
    }
    frames.push(Buffer.from(choice.slice(16).map((c,i)=>raw[i+16]^c)),...trees.map(t=>t.packet),corr);
  }
  const packet=Buffer.concat(frames);
  return {holes:256,rows:67,identities:256*67,typedColumns:4,treeBytes:packet.length,
    treesHash:sha(packet).toString('hex').toUpperCase()};
}
module.exports={byteCode,checkTensor,twoRows,typedReplay,rotReplay};
