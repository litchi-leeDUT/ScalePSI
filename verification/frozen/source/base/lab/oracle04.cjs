'use strict';
// A lazy table for finite tests, with explicit query ownership and no file I/O.
const assert=require('node:assert/strict');
const {randomBytes}=require('node:crypto');
const {decode,encode,mul,inv,at}=require('./field02.cjs');
const {xor,legal}=require('./wire04.cjs');

function exact(b,n){assert(Buffer.isBuffer(b)&&b.length===n,'width');return b;}
const word=b=>exact(b,32);
const key=b=>b.toString('hex');
const prefix=(a,r)=>{
  assert(r===0||r===1,'actor');
  if(a.kind==='left'){assert.equal(r,0);return Buffer.from(a.root);}
  assert(['joint','residue'].includes(a.kind));
  return Buffer.from(a.root+r+'/');
};
const payloadSize=a=>a.kind==='joint'?0:16*a.count;
function commitment(a,r,salt,value=Buffer.alloc(0)){
  return Buffer.concat([prefix(a,r),word(salt),exact(value,payloadSize(a))]);
}
function blockBase(a,seeds){
  assert.equal(a.kind,'joint');assert.equal(seeds.length,2);
  return Buffer.concat([Buffer.from(a.root+'expand/'),word(seeds[0]),word(seeds[1])]);
}
function counter(a,i,out=Buffer.alloc(8)){
  assert(Number.isSafeInteger(i)&&i>=0&&i<a.blocks,'counter');
  out.writeBigUInt64LE(BigInt(i));
  return out;
}
function block(a,seeds,i){return Buffer.concat([blockBase(a,seeds),counter(a,i)]);}

function treeID(g,j,t){
  assert([g,j,t].every(Number.isInteger)&&g>=0&&g<1024&&j>=0&&j<229&&t>=0&&t<31);
  return 0x300000000n+BigInt((g*512+j)*32+t);
}
function typedTree(scopeHash,g,j,t,tag,seed){
  assert(Number.isInteger(tag)&&((tag>=2&&tag<256)||
    (tag>=512&&tag<512+256*16&&(tag-512)%16<5)),'tree tag');
  const b=Buffer.alloc(64);b.write('TR32');
  b.writeBigUInt64LE(treeID(g,j,t),4);b.writeInt32LE(tag,12);
  exact(seed,16).copy(b,16);word(scopeHash).copy(b,32);
  return b;
}

class Table {
  #cells=new Map();
  #fresh;
  constructor(draw=()=>randomBytes(32)) {
    this.#fresh=draw;
    this.log=[];
  }
  get size(){return this.#cells.size;}
  seen(p){return this.#cells.has(key(p));}
  ask(p,who='external'){
    const id=key(p);
    if(!this.#cells.has(id))this.#cells.set(id,Buffer.from(word(this.#fresh())));
    const value=this.#cells.get(id);
    this.log.push({p:Buffer.from(p),who,value:Buffer.from(value)});
    return Buffer.from(value);
  }
  // An assignment is never a new external preimage. Keep old answers on conflict.
  assign(p,value){
    if(this.seen(p))return false;
    this.#cells.set(key(p),Buffer.from(word(value)));return true;
  }
  program(a,seeds,delta) {
    assert.equal(a.label,'refresh');assert.equal(2*a.blocks,a.count);
    exact(delta,32*a.blocks);
    const base=blockBase(a,seeds);
    const ids=Array.from({length:a.blocks},(_,j)=>key(Buffer.concat([base,counter(a,j)])));
    if(ids.some(id=>this.#cells.has(id)))return false;
    for(const [j,id] of ids.entries())
      this.#cells.set(id,Buffer.from(delta.subarray(32*j,32*j+32)));
    return true;
  }
}
function matches(p,start,n){
  return p.length===start.length+n && p.subarray(0,start.length).equals(start);
}
function freeze(table,a,r,digest){
  const start=prefix(a,r),size=32+payloadSize(a);
  const length=table.log.length;
  word(digest);
  const seen=table.log.find(e=>e.who==='external'&&matches(e.p,start,size)&&e.value.equals(digest));
  const pre=seen?.p.subarray(start.length);
  return {a,r,digest:Buffer.from(digest),length,
    frozen:pre?{salt:Buffer.from(pre.subarray(0,32)),value:Buffer.from(pre.subarray(32))}:null};
}
function opening(table,snap,salt,value=Buffer.alloc(0)){
  const {a,r,digest,length,frozen}=snap;
  const p=commitment(a,r,salt,value);
  if(!table.ask(p,'check').equals(digest))return 'reject';
  if(frozen && frozen.salt.equals(salt)&&frozen.value.equals(value))return 'bound';
  const prior=table.log.slice(0,length).some(e=>e.who==='external'&&e.p.equals(p));
  return prior?'collision':'late';
}

// Single-domain, same-arity vector normal form. Rows for ordinary shared
// openings and ExpectZero. Compute on the reference path, without k.
function vector(rows,c){
  assert(rows.length>0);
  const L=rows.map(({tag,z})=>tag^mul(c,z)),D=rows.map(({v,z})=>v^z);
  const pivot=D.findIndex(d=>d!==0n);
  const evalAt=k=>L.map((x,i)=>x^mul(c^k,D[i]));
  function candidate(bytes){
    const y=decode(bytes,rows.length);
    if(pivot<0)return null;
    const k=c^mul(y[pivot]^L[pivot],inv(D[pivot]));
    return evalAt(k).every((x,i)=>x===y[i])?k:null;
  }
  return {pivot,L,D,evalAt,candidate};
}
function layerDiff(v,snap,salt){
  assert.equal(snap.a.kind,'residue');word(salt);
  const f=snap.frozen;
  if(!f || !f.salt.equals(salt))return [1n];
  if(v.pivot<0)return [f.value.equals(encode(v.L))?0n:1n];
  const k=v.candidate(f.value);
  return k===null?[1n]:[k,1n];
}
// Assign the frozen preimage to the layer slot once. Other exact-address
// guesses (both roles, any time, even after stop) belong to Q_res.
function coverage(table,v,snap,salt){
  const {a,r,frozen:f}=snap;
  const target=f?commitment(a,r,f.salt,f.value):null;
  const diff=layerDiff(v,snap,salt);
  const guesses=[];
  for(const {p,who} of table.log){
    if(who!=='external')continue;
    for(const role of [0,1]){
      const start=prefix(a,role);
      if(!matches(p,start,32+payloadSize(a)))continue;
      if(target&&p.equals(target))continue; // fixed salt and full vector
      guesses.push({role,k:v.candidate(p.subarray(start.length+32))});
    }
  }
  return {diff,guesses,covered:k=>at(diff,k)===0n||guesses.some(x=>x.k===k)};
}

// Last four scheduled sends, roles 0 then 1. Opponent sees only its API.
// On a bad programming point, keep sending on schedule and use the unmodified table.
function close({a,table,side,request,reference,ideal,seed,opponent}) {
  assert(side===0||side===1);assert.equal(a.label,'refresh');
  const history=[];
  const stop=why=>({history,permit:false,why});
  if(!request.live||!request.bound||!legal(request.bound))return stop('abort');
  const u=exact(ideal(request.bound),32*a.blocks);
  const delta=xor(u,exact(reference,u.length));
  const honest=1-side,ask=p=>table.ask(p);
  // Here use a direct honest commitment. The distribution proof first
  // detaches this digest and pays for early touches before reattaching.
  const hc=table.ask(commitment(a,honest,seed),'honest');
  let snap,openingSeed,conflict=false;
  for(const tag of ['commit','open'])for(const r of [0,1]){
    if(tag==='open'&&r===honest&&snap.frozen){
      const seeds=side===0?[snap.frozen.salt,seed]:[seed,snap.frozen.salt];
      conflict=!table.program(a,seeds,delta);
    }
    const data=r===honest?(tag==='commit'?hc:seed):opponent.send(tag,ask);
    const body=Buffer.isBuffer(data)?Buffer.from(data):data;
    history.push({tag,r,body});
    if(body===null)return stop('refusal');
    if(!Buffer.isBuffer(body)||body.length!==32)return stop('format');
    if(r===side){
      if(tag==='commit')snap=freeze(table,a,side,body);
      else openingSeed=body;
    } else opponent.receive(tag,Buffer.from(body),ask);
  }
  const decision=opening(table,snap,openingSeed);
  if(conflict)return stop('conflict');
  if(decision!=='bound')return stop(decision);
  return {history,permit:true,why:'bound'};
}
// Only the service has the key and the aggregate. No key on a refused run.
function deliver(result,service){
  if(!result.permit)return null;
  const {keyShare,total,u}=service();
  return {keyShare,pair:xor(total,u)};
}
module.exports={prefix,commitment,blockBase,counter,block,treeID,typedTree,
  Table,freeze,opening,vector,layerDiff,coverage,close,deliver};
