'use strict';
// One exchange after the last checked block. No translated projection leaves
// this stage until the complete translation has succeeded. Test graphs only.
const assert=require('node:assert/strict');
const {createHash,randomBytes,timingSafeEqual}=require('node:crypto');
const {Q,encode,decode}=require('../base/lab/field02.cjs');
const {bit}=require('../base/lab/pool05.cjs');
const {describe,source,translate}=require('./backend05.cjs');
const {scoped}=require('./vole02.cjs');
const {rotSource06}=require('./bits04.cjs');
const {branches}=require('./rot06.cjs');
const spent=new WeakSet();
const fresh=()=>decode(randomBytes(16),1)[0];
const valid=k=>typeof k==='bigint'&&k>=0n&&k<Q;
const hash=(prefix,b)=>createHash('sha256').update(prefix).update(b).digest();
const exchange=[['seal','A'],['nonce','B'],['open','A']].map(([t,role])=>
  ({phase:'correlation',tag:'j7/'+t,role,len:32}));

function layout(items,rg=1,{field=50000,binary=655360}={},single=field){
  assert([1,2].includes(rg)&&Number.isInteger(field)&&field>0&&field<=50000&&
    Number.isInteger(binary)&&binary>0&&binary<=655360&&items.length);
  assert(Number.isInteger(single)&&single>0&&single<=require('./packed03.cjs').singleCap);
  const names=new Set(),blocks=[];
  for(const {name,count,sender} of items){
    const spec=describe(name),{V,kind,scalar}=spec,rot=scalar==='rot';
    assert(!names.has(name)&&V===sender&&Number.isSafeInteger(count)&&count>0&&count<=1e9,'plan');
    names.add(name);
    const cap=kind==='bit'?binary:scalar==='omega'?field:single,g=rot?rg:2;
    for(let j=0;j*cap<count;j++){
      const at=j*cap,n=Math.min(count-at,cap),width=kind==='bit'?Math.ceil(n/8):16*n;
      // Identity here is a scope, not the numerical scalar. Zero is legal.
      const auth=scalar==='k'||scalar==='omega';
      const keyID=auth?scalar+'/'+V:rot?name+'/'+j:name;
      const path='7/'+name+'/'+j;
      blocks.push(Object.freeze({...spec,name,count,j,at,n,g,auth,rot,keyID,path,
        addr:path+'/'+[count,cap,n,g].join('/')+'/',width,len:48+width+16*n}));
    }
  }
  return Object.freeze(blocks);
}
function root(sid,blocks){
  assert.match(sid,/^[a-f0-9]{64}$/);
  const id=hash('ScalePSI36/07/plan/',JSON.stringify(blocks.map(b=>b.addr)));
  return 'ScalePSI36/07/'+sid+'/'+id.toString('hex')+'/';
}
async function joint(io,prefix){
  const A=io.role==='A',x=A?randomBytes(32):null;
  const send=(i,data)=>io.frame(exchange[i].tag,exchange[i].role,32,data);
  const c=await send(0,A?hash(prefix+'commit/',x):null);
  const y=await send(1,A?null:randomBytes(32));
  const a=await send(2,x);
  assert(timingSafeEqual(c,hash(prefix+'commit/',a)),'joint opening');
  return Buffer.concat([a,y]);
}
function expand(addr,seed,len){
  return createHash('shake256',{outputLength:len}).update(addr+'translate/').update(seed).digest();
}
const word=(b,i=0)=>b.readBigUInt64LE(i)|(b.readBigUInt64LE(i+8)<<64n);
function project(b,r,k,f,bytes){
  assert.equal(bytes.length,b.len);
  return r.map((w,i)=>translate(w,k,b.kind==='bit'?BigInt(bit(bytes.subarray(48),i)):
    word(bytes,48+16*i),word(bytes,48+b.width+16*i),f));
}
function setRow(buf,b,i,d,e){
  if(b.kind==='bit'){
    assert(d===0n||d===1n);
    const p=48+(i>>3),mask=1<<(i%8);
    buf[p]=(buf[p]&~mask)|(Number(d)*mask);
  }else encode([d]).copy(buf,48+16*i);
  encode([e]).copy(buf,48+b.width+16*i);
}
async function generate(io,key,omega,items,rg=1,limits,cache){
  assert(io.phase===1&&['A','B'].includes(io.role)&&valid(key)&&valid(omega)&&!spent.has(io),'spent or invalid session');
  spent.add(io);
  const blocks=layout(items,rg,limits),prefix=root(io.sid,blocks);
  cache?.begin(blocks,io.role);
  const raw=[],scalars=new Map(),out=Object.create(null);
  for(const b of blocks){
    const sub=scoped(io,b.path);
    if(b.V===io.role&&!scalars.has(b.keyID))
      scalars.set(b.keyID,b.auth?(b.scalar==='k'?key:omega):fresh());
    const k=scalars.get(b.keyID);
    const r=b.rot?await rotSource06(sub,k,b.n,b.g):await source(sub,{...b,k});
    assert.equal(r.length,b.n);
    if(cache)cache.put(b,r);
    else raw.push(r);
  }
  const seed=await joint(io,prefix),shifts=new Map();
  cache?.unlock();
  for(const [i,b] of blocks.entries()){
    const addr=prefix+b.addr,bytes=expand(addr,seed,b.len);
    if(!shifts.has(b.keyID))shifts.set(b.keyID,b.auth?0n:word(bytes));
    const f=shifts.get(b.keyID),k=scalars.get(b.keyID),V=k!==undefined;
    const r=project(b,cache?cache.take(b):raw[i],k,f,bytes);
    if(!cache)raw[i]=null;
    if(b.rot){
      const words=()=>new Uint16Array(b.count);
      const dst=out[b.name]??=(V?{first:words(),second:words()}:{choice:new Uint8Array(b.count),picked:words()});
      branches(r,V?k^f:undefined,addr,bytes.subarray(16,48),dst,b.at);
      // This delta has no consumer or public output after the last branch.
      scalars.delete(b.keyID);shifts.delete(b.keyID);
    }else{
      const dst=out[b.name]??={rows:[]};
      if(V&&!b.auth)dst.delta=k^f;
      for(const x of r)dst.rows.push(x);
    }
  }
  return out;
}
module.exports={exchange,layout,root,generate,project,setRow,word,joint,expand};
