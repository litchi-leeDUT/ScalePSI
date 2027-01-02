'use strict';
// Local projections only. The default adapter really calls two checked
// extensions per block. The base OTs and their joint security remain experimental.
const {randomBytes,createHash,timingSafeEqual}=require('node:crypto');
const {requireOK:check}=require('../base/lab/config05.cjs');
const {Q,mul}=require('../base/lab/field02.cjs');
const {bit}=require('../base/lab/pool05.cjs');
const {scoped}=require('./vole02.cjs');
const {packed,cap:fieldCap}=require('./packed03.cjs');
const {bits,cap:bitCap}=require('./bits04.cjs');
const peer=x=>x==='A'?'B':'A';
const valid=x=>typeof x==='bigint'&&0n<=x&&x<Q;
const word=(b,i=0)=>b.readBigUInt64LE(i)|(b.readBigUInt64LE(i+8)<<64n);
const hash=(a,x)=>createHash('sha256').update(a).update(x).digest();
const active=new WeakSet();

function describe(name){
  const [id,who,what]=name.split('/');
  let H,kind,scalar;
  if(/^(old|new)\/[AB]\/(bit|field)$/.test(name)||/^main\/[AB]$/.test(name)){
    H=who;kind=what||'field';scalar=id==='new'?'omega':'k';
  }else if(/^(old|new)\/(alpha|beta)$/.test(name)){
    H=who==='alpha'?'B':'A';kind='field';scalar='long';
  }else if(/^(old|new)\/rot$/.test(name)||/^tree(0|[1-9][0-9]{0,3})$/.test(name)){
    H='B';kind='bit';scalar=who==='rot'?'rot':'tree';
  }else throw Error('backend label');
  return {H,V:peer(H),kind,scalar};
}

// The source must bind one prescribed V scalar across chunks of a pool,
// supply the opposite projection on H, and finish all tests before returning.
async function source(io,{kind,H,k,n,g}){
  // packed03's API also takes a local key argument on H. It is ignored there.
  const b=kind==='field'?await packed(io,H,k??0n,n,g):await bits(io,'old',H,k,n,g);
  const r=b.take(n);b.exhaust();return r;
}

// V binds its seed before H supplies the second seed. Never derive the
// public offsets before both the reference comparison and this opening.
async function offsets(io,V,addr,size){
  const mine=io.role===V,x=mine?randomBytes(32):null;
  const commit=v=>hash(addr+'commit/',v);
  const seal=await io.frame('seal',V,32,mine?commit(x):null);
  const y=await io.frame('nonce',peer(V),32,mine?null:randomBytes(32));
  const opened=await io.frame('open',V,32,x);
  check(timingSafeEqual(seal,commit(opened)),'refresh opening');
  return createHash('shake256',{outputLength:size}).update(addr+'translate/').update(opened).update(y).digest();
}
function translate(w,k,d,e,f){
  if(k!==undefined)return {v:0n,t:w.t^e^mul(k,d)};
  const v=w.v^d;
  return {v,t:w.t^e^mul(f,v)};
}
// Keep branch numbers even at delta=0. Only the low two bits leave this adapter.
function rot(rows,k,addr,salt){
  const sender=k!==undefined;
  const result=sender?{first:[],second:[]}:{choice:[],picked:[]};
  const prefix=createHash('sha256').update(addr+'rot/').update(salt);
  const buf=Buffer.alloc(21);
  function out(i,b,t){
    buf.writeUInt32LE(i);buf[4]=b;
    buf.writeBigUInt64LE(BigInt.asUintN(64,t),5);buf.writeBigUInt64LE(t>>64n,13);
    return BigInt(prefix.copy().update(buf).digest()[0]&3);
  }
  for(const [i,{v,t}] of rows.entries()){
    if(sender){
      result.first.push(out(i,0,t));result.second.push(out(i,1,t^k));
    }else{
      result.choice.push(Number(v));result.picked.push(out(i,Number(v),t));
    }
  }
  buf.fill(0);
  return result;
}

function session(io,key,omega,{g=2,field=fieldCap,binary=bitCap,backend=source}={}){
  check(io.phase===1&&/^[0-9a-f]{64}$/.test(io.sid)&&['A','B'].includes(io.role)&&
    io.peer===peer(io.role)&&valid(key)&&valid(omega)&&!active.has(io),'backend session');
  check([2,3].includes(g)&&Number.isSafeInteger(field)&&field>=1&&field<=fieldCap&&
    Number.isSafeInteger(binary)&&binary>=1&&binary<=bitCap&&typeof backend==='function','backend config');
  active.add(io);
  const used=new Set();
  let busy=false,failed=false;
  return async function take(name,count){
    const spec=describe(name),{H,V,kind,scalar}=spec;
    check(!busy&&!failed&&!used.has(name)&&io.phase===1,'backend spent');
    check(Number.isSafeInteger(count)&&count>0&&count<=1e9,'pool size');
    busy=true;used.add(name);
    const mine=io.role===V,isRot=scalar==='rot',small=kind==='bit';
    const cap=small?binary:field,random=!['k','omega'].includes(scalar);
    const privateKey=()=>mine?word(randomBytes(16)):undefined;
    const k0=random?privateKey():(mine?(scalar==='k'?key:omega):undefined);
    let f=0n;
    const dest=isRot?(mine?{first:[],second:[]}:{picked:[],choice:[]}):{rows:[]};
    try{
      for(let j=0;j*cap<count;j++){
        const n=Math.min(cap,count-j*cap),k=isRot&&j?privateKey():k0;
        const id='5/'+name+'/'+j,sub=scoped(io,id);
        const addr='ScalePSI36/05/'+sub.sid+'/'+name+'/'+[count,cap,j,n,g].join('/')+'/';
        const r=await backend(sub,{...spec,k,n,g});
        check(Array.isArray(r)&&r.length===n,'backend projection');
        for(const w of r)check(w&&valid(w.t)&&valid(w.v)&&
          (mine?w.v===0n:!small||w.v<=1n),'backend projection');
        const width=small?Math.ceil(n/8):16*n;
        const bytes=await offsets(sub,V,addr,48+width+16*n);
        // f is public, chosen once for a long scalar or a bucket difference.
        // Separate ROT chunks never share the inner COT difference.
        if(random&&(!j||isRot))f=word(bytes);
        const delta=mine?k^f:undefined;
        const body=bytes.subarray(48),rows=r.map((w,i)=>translate(w,k,
          small?BigInt(bit(body,i)):word(body,16*i),word(body,width+16*i),f));
        if(isRot){
          const z=rot(rows,delta,addr,bytes.subarray(16,48));
          for(const p of Object.keys(z))for(const x of z[p])dest[p].push(x);
        }else{
          if(random&&mine)dest.delta=delta;
          for(const w of rows)dest.rows.push(w);
        }
      }
      return dest;
    }catch(err){failed=true;throw err;}
    finally{busy=false;}
  };
}
module.exports={describe,source,translate,rot,session,offsets};
