'use strict';
// A whole batch of field lines from 2 or 3 coded columns. Each column
// uses its own 248 choices. The tree difference is never an internal key.
const {randomBytes,createHash,timingSafeEqual}=require('node:crypto');
const {vec,mul,sum,encode,decode,Q}=require('../base/lab/field02.cjs');
const {byteCode,bank}=require('../base/lab/ports09.cjs');
const {requireOK:check}=require('../base/lab/config05.cjs');
const {fixed}=require('./fixed01.cjs');
const {scoped}=require('./vole02.cjs');
const peer=p=>p==='A'?'B':'A';
const word=()=>decode(randomBytes(16),1)[0];
const digest=(a,x)=>createHash('sha256').update(a).update(x).digest();
const shake=(a,x,n)=>createHash('shake256',{outputLength:n}).update(a).update(x).digest();
const cap=50000,tests=64;
// A one-group path has only 15 redundant symbols per row.
const singleCap=Math.min(2**23/32,Math.floor((2**22-31*112)/15)-1-tests);
const started=new WeakMap();
let cached;
function code(){
  if(cached)return cached;
  const C=byteCode();
  const table=vec(256,i=>Uint8Array.from(vec(256,j=>C.times(i,j))));
  // Bit checks in MSB-first tree order. Parity of 120 corrected choices
  // under the SAME, hidden, tree difference (not the W verification point).
  const parity=vec(120,i=>[128+i]);
  for(let k=0;k<128;k++){
    const out=C.extend(vec(16,i=>i===(k>>3)?128>>(k&7):0));
    for(let i=0;i<120;i++)if(out[16+(i>>3)]&(128>>(i&7)))parity[i].push(k);
  }
  return cached={...C,table,parity};
}
function syndrome(rows,delta,C){
  const H=delta!==undefined;
  const holes=H?null:vec(31,j=>vec(8,l=>1-Number(rows[8*j+l].v)).reduce((a,x)=>2*a+x));
  const choice=H?null:C.extend(holes);
  const flip=Buffer.from(vec(15,i=>H?0:choice[16+i]^holes[16+i]));
  const tags=C.parity.map(js=>sum(js.map(k=>rows[k].t)));
  return {choice,flip,tags};
}
function verifyCode(tags,flip,mac,delta){
  for(let i=0;i<120;i++){
    // For c=1-choice the constant correction vanishes since RS(255,...,255) is constant.
    const bit=(flip[i>>3]>>(7-(i&7)))&1;
    check((tags[i]^(bit?delta:0n))===mac[i],'choice syndrome');
  }
}
// Puncture before leaf expansion. On H, mark is the public relabelling,
// on V it is the hole. There are no choices or secret paths on the wire.
const opt=require('../../kernel.cjs');
function tree(C,addr,rows,delta,mark,path,h){
  const H=delta!==undefined;
  const bit=j=>(mark>>(7-j))&1;
  const key=j=>rows[j].t^(H&&bit(j)?delta:0n);
  const hashNode=opt.oracle(addr+'node/');
  let hole=bit(0),nodes=Array(2);
  if(H)nodes=[key(0),key(0)^delta];else nodes[1-hole]=key(0);
  for(let j=1;j<8;j++){
    const w=1<<j,z=Array(2*w);
    let a=key(j);
    for(let i=0;i<w;i++)if(H||i!==hole){
      const hash=hashNode(w+i,nodes[i]);
      z[2*i]=opt.asWord(hash);
      z[2*i+1]=nodes[i]^z[2*i];
      a^=H?z[2*i]:z[2*i+1-bit(j)];
    }
    const part=path.subarray(16*(j-1),16*j);
    hole=hole*2+bit(j);
    if(H)encode([a]).copy(part);else z[hole^1]=a^decode(part,1)[0];
    nodes=z;
  }
  const r=Buffer.alloc(h),s=Buffer.alloc(h),leaf=opt.oracle(addr+'leaf/',h);
  for(let i=0;i<256;i++)if(H||i!==hole){
    const data=leaf(i,nodes[i]);
    const product=C.table[i];
    for(let j=0;j<h;j++){
      r[j]^=data[j];s[j]^=product[data[j]];
    }
  }
  return {r,s};
}
function foldByte(C,x,coins){
  const n=x.length-tests;
  check(n>0&&coins.length===n*tests,'fold dimensions');
  const out=Buffer.from(x.subarray(n));
  for(let i=0;i<n;i++){
    const t=C.table[x[i]];
    for(let j=0;j<tests;j++)out[j]^=t[coins[i*tests+j]];
  }
  return out;
}
function compact(C,rows,weights,n){
  return vec(n,i=>sum(weights.map((u,g)=>mul(u,C.join(
    vec(31,t=>rows[31*g+t].s[i]))))));
}
async function batch(io,H,key,n,g,id,fault){
  const V=peer(H),mine=io.role===H,C=code();
  const prefix='p3/'+H+'/'+g+'/'+id+'/',addr='ScalePSI36/'+io.sid+'/'+prefix+n+'/';
  const h=n+1+tests,width=31*g,tail=width-16;
  const delta=mine?require('../../registry.cjs').inner():undefined;
  const source=await fixed(scoped(io,prefix+'tree'),H,8*width,delta);
  const anchor=await fixed(scoped(io,prefix+'anchor'),V,128,mine?undefined:key);
  const [base]=anchor.take(1,128);anchor.exhaust();
  const rows=source.take(8*width,1);source.exhaust();
  const frame=(t,p,size,data)=>io.frame(prefix+t,p,size,io.role===p?data:null);
  const codes=vec(g,i=>syndrome(rows.slice(248*i,248*i+248),delta,C));
  const msg=Buffer.concat(codes.map(x=>Buffer.concat([x.flip,encode(x.tags)])));
  if(!mine&&fault==='code')msg[15]^=1;
  const proof=await frame('code',V,1935*g,msg);
  for(const [i,x] of codes.entries()){
    const pos=1935*i;
    x.flip=proof.subarray(pos,pos+15);
    if(mine)verifyCode(x.tags,x.flip,decode(proof.subarray(pos+15,pos+1935),120),delta);
  }
  // First 16 trees of the first group determine every common row.
  const length=112*width+h*tail;
  function compute(packet){
    const trees=vec(width,t=>{
      const c=codes[Math.floor(t/31)],j=t%31;
      const mark=mine?(j<16?0:c.flip[j-16]):c.choice[j];
      const z=tree(C,addr+t+'/',rows.slice(t*8,t*8+8),delta,mark,
        packet.subarray(112*t,112*t+112),h);
      if(!mine){
        const tab=C.table[mark],start=112*width+(t-16)*h;
        for(let i=0;i<h;i++)z.s[i]^=tab[z.r[i]^(t<16?0:packet[start+i])];
      }
      return z;
    });
    if(mine)for(let i=0;i<h;i++){
      const w=C.extend(vec(16,j=>trees[j].r[i]));
      for(let t=16;t<width;t++)packet[112*width+(t-16)*h+i]=trees[t].r[i]^w[t%31];
    }
    return trees;
  }
  const packet=mine?Buffer.alloc(length):null;
  let t=mine?compute(packet):null;
  if(mine&&fault==='path')packet[0]^=1;
  const wire=await frame('path',H,length,packet);
  if(!mine)t=compute(wire);
  // All paths and symbol corrections are locked before these random rows.
  const seed=await frame('seed',V,32,mine?null:randomBytes(32));
  const coins=shake(addr+'fold/',seed,(h-tests)*tests);
  const f=t.map(x=>foldByte(C,x.s,coins));
  const response=mine?Buffer.concat([...t.slice(0,16).map(x=>foldByte(C,x.r,coins)),...f]):null;
  if(mine&&fault==='fold')response[tests*16]^=1;
  const transcript=await frame('fold',H,tests*(width+16),response);
  if(!mine)for(let i=0;i<tests;i++){
    const x=C.extend(vec(16,j=>transcript[tests*j+i]));
    for(let l=0;l<width;l++){
      const c=codes[Math.floor(l/31)].choice[l%31];
      check(f[l][i]===(transcript[tests*(16+l)+i]^C.times(c,x[l%31])),'packed fold');
    }
  }
  // Fresh compression coefficients are sampled only AFTER the verifier accepts.
  let params;
  if(!mine){
    const u=[1n,...decode(randomBytes(16*(g-1)),g-1)];
    const b=sum(u.map((v,i)=>mul(v,C.from(codes[i].choice))));
    params=encode([...u.slice(1),b^key^BigInt(fault==='e')]);
  }
  const z=decode(await frame('mix',V,16*g,params),g),e=z.pop();
  const tags=compact(C,t,[1n,...z],n+1);
  const out=tags.map((a,i)=>{
    const v=mine?C.from(vec(16,j=>t[j].r[i])):0n;
    return {v,t:a^mul(e,v)};
  });
  // A separate, still uniform row and one independent W(k). Never use
  // the 64 proof coordinates or this row for a later binding.
  const test=out.pop();
  const [d]=decode(await frame('d',H,16,encode([test.v^base.v^BigInt(fault==='d')])),1);
  const y=test.t^base.t^(mine?0n:mul(key,d));
  const tok=digest(addr+'match/',encode([...z,e,d,y]));
  if(mine&&fault==='digest')tok[0]^=1;
  const sent=await frame('digest',H,32,tok);
  if(!mine)check(timingSafeEqual(sent,tok),'packed anchor');
  const ans=await frame('answer',V,16,encode([y^BigInt(fault==='answer')]));
  check(decode(ans,1)[0]===y,'packed answer');
  return out;
}
async function packed(io,H,key,n,g=3,limit=cap,fault=''){
  check(io.phase===1&&['A','B'].includes(H)&&[2,3].includes(g)&&
    Number.isSafeInteger(n)&&n>0&&Number.isSafeInteger(limit)&&limit>0&&limit<=cap&&
    typeof key==='bigint'&&key>=0n&&key<Q,'packed shape');
  const used=started.get(io)??new Set();
  check(!used.has(H),'spent packed direction');
  used.add(H);started.set(io,used);
  const out=[];
  for(let j=0;j*limit<n;j++){
    const rows=await batch(io,H,key,Math.min(limit,n-j*limit),g,j,fault);
    for(const w of rows)out.push(w);
  }
  return bank(out);
}
// Only for the ordered, filtered construction. No independent W guarantee.
async function filteredField(io,H,k,n){
  check(io.phase===1&&['A','B'].includes(H)&&Number.isSafeInteger(n)&&n>0&&n<=singleCap&&
    (io.role===H?k===undefined:typeof k==='bigint'&&k>=0n&&k<Q)&&!started.has(io),'filtered field');
  started.set(io,new Set([H]));
  return batch(io,H,k,n,1,0);
}
module.exports={packed,code,syndrome,verifyCode,foldByte,cap,tests,filteredField,singleCap};

module.exports.tree=tree;
