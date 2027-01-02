'use strict';
// Local interoperability diagnostic. No socket, disk, collector or recorded secrets.
const assert=require('node:assert/strict');
const {MessageChannel}=require('node:worker_threads');
const {randomBytes}=require('node:crypto');
const {MemoryChannel}=require('./worker09.cjs');
const {grouped}=require('./fold09.cjs');
const {extend,correlated}=require('./ot09.cjs');
const {encode,decode,vec,mul,inv,Q}=require('./field02.cjs');
const {hash}=require('../tools/score.cjs');
const word=()=>decode(randomBytes(16),1)[0];
const square=x=>mul(x,x);
function orbits(d){
  assert(Number.isInteger(d)&&d>=1&&d<=256);
  const chains=[];
  for(let j=1;j<=d;j+=2){
    const row=[];
    for(let k=j;k<=d;k*=2)row.push(k);
    chains.push(row);
  }
  assert.deepEqual(chains.flat().sort((a,b)=>a-b),vec(d,i=>i+1));
  return chains;
}
const basis=[vec(128,j=>1n<<BigInt(j))];
for(let i=1;i<9;i++)basis.push(basis.at(-1).map(square));
function apply(row,x){
  assert.equal(row.length,x.length);
  return row.reduce((s,c,i)=>s^mul(c,x[i]),0n);
}
function inverse(matrix){
  const n=matrix.length;
  const a=matrix.map((r,i)=>{
    assert.equal(r.length,n);
    return r.concat(vec(n,j=>BigInt(i===j)));
  });
  for(let i=0;i<n;i++){
    const k=a.findIndex((r,j)=>j>=i&&r[i]!==0n);
    assert(k>=i,'dependent columns');
    [a[k],a[i]]=[a[i],a[k]];
    const scale=inv(a[i][i]);
    a[i]=a[i].map(v=>mul(v,scale));
    for(let j=0;j<n;j++)if(j!==i){
      const c=a[j][i];
      a[j]=a[j].map((v,t)=>v^mul(a[i][t],c));
    }
  }
  return a.map(r=>r.slice(n));
}
function coordinates(h){
  assert(Number.isInteger(h)&&h>=1&&h<=basis.length);
  const rows=basis.slice(0,h),right=inverse(rows.map(r=>r.slice(0,h)));
  const map=x=>{
    assert.equal(x.length,128);
    return rows.map(r=>apply(r,x));
  };
  const lift=(y,tail)=>{
    assert.equal(tail.length,128-h);
    assert.equal(y.length,h);
    const head=y.map((z,j)=>z^apply(rows[j].slice(h),tail));
    return right.map(r=>apply(r,head)).concat(tail);
  };
  return {map,lift};
}
// Separate the two local maps. K0 is available before the offset opens.
// Only the holder learns the root or the value bits.
function expand(pads,h,holder){
  assert.equal(pads.length,128);
  const t=pads.map(w=>{
    assert(w.t>=0n&&w.t<Q&&[0n,1n].includes(w.v)&&(holder||!w.v),'bit line');
    return w.t;
  });
  const v=pads.reduceRight((x,w)=>(x<<1n)^w.v,0n);
  return {v,t:coordinatesFor(h).map(t)};
}
const maps=new Map();
function coordinatesFor(h){
  if(!maps.has(h))maps.set(h,coordinates(h));
  return maps.get(h);
}
function checkRow(d,root,key,pads,verification){
  assert(root>0n&&root<Q&&key>=0n&&key<Q);
  const chains=orbits(d);
  const size=128*chains.length;
  assert.equal(pads.length,size);assert.equal(verification.length,size);
  const powers=[1n];for(let j=1;j<=d;j++)powers.push(mul(powers[j-1],root));
  let checks=0,offsets=0;
  for(const [i,chain] of chains.entries()){
    const part=a=>a.slice(128*i,128*i+128);
    const a=part(pads),b=part(verification),h=chain.length;
    for(let j=0;j<128;j++)assert.equal(a[j].t^b[j].t,mul(key,a[j].v),'bit authentication');
    const owner=expand(a,h,true),verifier=expand(b,h,false);
    // Test the right lock on the original pads. The verifier only needs
    // verifier.t. The following checks combine local states in the harness.
    let r=owner.v,delta=owner.v^powers[chain[0]];
    offsets++;
    for(const [t,j] of chain.entries()){
      const offset=delta;
      assert.equal(r^offset,powers[j]);
      assert.equal(verifier.t[t],owner.t[t]^mul(key,r),'raw verifier');
      assert.equal(verifier.t[t]^mul(key,offset),owner.t[t]^mul(key,powers[j]),'shifted verifier');
      const u=word(),corr=j===1?0n:word(),raw=powers[j]^corr;
      const mask=word(),s=word(),T=s^mul(raw,mask);
      const t0=T^mul(u,verifier.t[t]);
      const shiftedT=t0^mul(mul(u,key),offset^corr);
      const shiftedS=s^mul(u,owner.t[t]);
      assert.equal(shiftedS^shiftedT,mul(raw,mask^mul(u,key)),'table shift');
      checks++;
      r=square(r);delta=square(delta);
    }
  }
  return {degrees:checks,representatives:offsets,coordinates:size,offsetBytes:16*offsets};
}
async function live(){
  const {port1,port2}=new MessageChannel();
  const A=new MemoryChannel('A',port1),B=new MemoryChannel('B',port2);
  const key=word(),d=229,count=128*orbits(d).length;
  let root;do{root=word();}while(!root);
  const role=async io=>{
    io.fold09=(_,t,c,w)=>grouped(t,c,w);
    await io.setup(hash('v35/orbit10/test-one-row'));
    io.advance('correlation');
    const pool=await extend(io,'B',count);
    const lines=await correlated(io,pool,'B','orbit10',count,1,io===B?key:undefined);
    pool.exhaust();
    await io.agree('ports');
    io.checkpoint();
    return lines;
  };
  try{
    const [a,b]=await Promise.all([role(A),role(B)]);
    assert.equal(A.sid,B.sid);assert.equal(A.written,B.read);assert.equal(A.read,B.written);
    for(const i of [0,1]){
      assert.equal(A.streams[i].sent,B.streams[i].received);
      assert.equal(A.streams[i].received,B.streams[i].sent);
    }
    const checked=checkRow(d,root,key,a,b);
    const overhead=128*66+16*128+4*32;
    const correlation=A.sent.correlation+B.sent.correlation;
    const tags=['base/B/S','base/B/R','ext/B/U0','ext/B/U1','ext/B/U2','ext/B/U3',
      'ext/B/challenge','ext/B/proof','ext/B/accepted','ext/B/accepted','cot/orbit10','ports','ports'];
    const headers=tags.reduce((x,t)=>x+16+t.length,0);
    assert.equal(correlation,count*32+overhead+64+headers);
    return {status:'single-process diagnostic only',...checked,setup:A.sent.setup+B.sent.setup,
      correlation,headers,overhead,usablePayload:count*32};
  }finally{port1.close();port2.close();}
}
module.exports={orbits,coordinates,inverse,expand,checkRow,live};
if(require.main===module)live().then(x=>console.log(JSON.stringify(x,null,2))).catch(()=>{
  console.error('orbit diagnostic failed');process.exitCode=1;
});
