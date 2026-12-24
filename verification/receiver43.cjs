'use strict';
// Local receiver primitives. Only the current frame comes from the link.
// Keys, folded verification columns and opened-value residues are local state.
// This does not generate the upstream role's private material.
const assert=require('node:assert/strict');
const crypto=require('node:crypto');
const P=require('./frozen/plan38.cjs');
const F=require('./frozen/source/base/lab/field02.cjs');
const {code,verifyCode}=require('./frozen/source/candidate/wired/lab/packed03.cjs');
const {verifyFold}=require('./frozen/source/candidate/wired/lab/bits04.cjs');
const {maps}=require('./frozen/source/candidate/wired/lab/narrow06.cjs');
const {embedding}=require('./frozen/source/base/lab/supply06.cjs');
const {mul,decode,encode}=F;
const bcode=code(),emb=embedding();
const same=(x,y)=>Buffer.isBuffer(x)&&Buffer.isBuffer(y)&&x.length===y.length&&crypto.timingSafeEqual(x,y);
const word=(w)=>typeof w==='bigint'&&w>=0n&&w<F.Q;
function ro(sid,r,purpose,role,chunks){
  assert(chunks.every(Buffer.isBuffer));
  return crypto.createHash('sha256').update(P.name(sid,r,purpose,role,[32],chunks)).digest();
}
function interpolate(values,k){
  assert(word(k)&&[2,34].includes(values.length)&&values.every(word));
  if(k<BigInt(values.length))return values[Number(k)];
  const num=[],den=[];
  for(let i=0;i<values.length;i++){
    let a=values[i],b=1n;
    for(let j=0;j<values.length;j++)if(i!==j){
      a=mul(a,k^BigInt(j));b=mul(b,BigInt(i^j));
    }
    num.push(a);den.push(b);
  }
  return F.inverses(den).reduce((z,y,i)=>z^mul(y,num[i]),0n);
}
function audit(r,b,w){
  if(!Array.isArray(w.syn)||w.syn.length!==208||typeof w.choices!=='bigint'||w.choices<0n||w.choices>=1n<<208n)return false;
  const read=i=>b.readBigUInt64LE(i*10)|(BigInt(b.readUInt16LE(i*10+8))<<64n);
  const g=read(0);
  let diff=0n;
  for(let i=0;i<208;i++)
    diff|=w.syn[i]^read(i+1)^((w.choices>>BigInt(i)&1n)?g:0n);
  return diff===0n;
}
function fold(r,b,w){
  const g=Number(r.scope.split('/').at(-2));
  if(![1,2].includes(g))return false;
  if(r.scope.includes('/b9/')){
    if(!Buffer.isBuffer(w.holes)||w.holes.length!==16*g||!Buffer.isBuffer(w.expected))return false;
    verifyFold(b,w.expected,w.holes);return true;
  }
  if(!r.scope.includes('/p3/')||w.holes.length!==31*g||w.expected.length!==31*g*64)return false;
  let diff=0;
  for(let i=0;i<64;i++){
    const c=bcode.extend(Array.from({length:16},(_,j)=>b[j*64+i]));
    for(let j=0;j<31*g;j++)diff|=b[(16+j)*64+i]^w.expected[j*64+i]^bcode.times(w.holes[j],c[j%31]);
  }
  return diff===0;
}
function kind(r){
  if(r.phase===0&&r.tag==='correction'&&r.scope.startsWith('top/'))return 'freeze';
  if(r.check==='canonical points'||r.check==='lock paths'||!r.check)return 'read';
  if(r.check==='peer opening'||r.check==='open')return 'open';
  if(r.check==='peer residue')return 'residue';
  return r.check;
}
// Validity of an opening is bound to the original commitment's slot, not the opening slot.
function anchor(L,r){
  let j;
  if(r.check==='open')j=r.slot-2;
  else if(r.check==='left')j=r.slot-3;
  else j=r.slot-2;
  if(r.check==='left'){
    const start=56174+5*Number(r.scope.slice(4));j=start+4;
  }
  const a=L[j];
  assert(a&&a.sender===r.sender&&a.scope===r.scope);
  if(r.check==='left')assert.equal(a.tag,'leftSeal');
  else if(r.check==='peer residue')assert.equal(a.tag,'MAC.digest');
  else if(r.check==='open')assert(['seal','commit'].includes(a.tag));
  else assert.equal(a.tag,r.tag==='reveal'?'commit':r.tag.replace('.open','.commit'));
  return a;
}
// All failing checks are absorbing at the current record. No accept flag argument.
function check(L,sid,r,b,w){
  try{
    if(!P.parse(r,b))return false;
    switch(kind(r)){
    case 'read':case 'freeze':return true; // deterministic updates follow consumption
    case 'plan':case 'agreement':return same(w.digest,b);
    case 'audit':return audit(r,b,w);
    case 'syndrome':
      if(!word(w.delta)||w.tags.length*1935!==b.length)return false;
      for(let j=0;j<w.tags.length;j++){
        const t=j*1935;
        if(w.tags[j].length!==120||!w.tags[j].every(word))return false;
        verifyCode(w.tags[j],b.subarray(t,t+15),decode(b.subarray(t+15,t+1935),120),w.delta);
      }
      return true;
    case 'fold':return fold(r,b,w);
    case 'trial':{
      if(!word(w.y)||w.mix.length!==L[r.slot-2].bytes||w.d.length!==16)return false;
      return same(ro(sid,r,'trial',r.sender,[w.mix,w.d,encode([w.y])]),b);}
    case 'trial answer':return word(w.y)&&same(encode([w.y]),b);
    case 'restriction':{
      if(!word(w.key)||w.ver.length!==128||!w.ver.every(word))return false;
      const {D}=maps(r.scope.split('/').at(-1),emb);
      const y=decode(b,256);
      return w.ver.every((x,j)=>D(y[2*j])===0n&&(x^mul(w.key,y[2*j]))===y[2*j+1]);}
    case 'proof':
      return interpolate(decode(b,b.length/16),w.key)===require('./constraints43.cjs').target(L,r,w);
    case 'residue':
      return w.v.length>0&&w.v.every(word)&&same(ro(sid,anchor(L,r),'residue',r.sender,[b,encode(w.v)]),w.commit);
    case 'open':return same(ro(sid,anchor(L,r),'seed',r.sender,[b]),w.commit);
    case 'left':{
      const pieces=[w.salt,w.guard,w.powers,b];
      if(pieces.some((p,i)=>p.length!==L[r.slot-3+i].bytes))return false;
      return same(ro(sid,anchor(L,r),'left',r.sender,pieces),w.commit);}
    default:return false;
    }
  }catch{return false;}
}
class Receiver{
  #c;#sid;#next;#i;#parts=[];#stopped=false;
  #log=crypto.createHash('sha256');#pending=new Map();#ack=null;#before=null;#six=[];#plan;
  #state(r,local){
    const v={...local},k=kind(r),L=this.#c.logical,m=this.#pending;
    if(k==='agreement'){
      if(r.sender==='A'){
        this.#ack=r.scope==='deliver'?ro(this.#sid,r,'confirm','P',[this.#before,...this.#six]):
          ro(this.#sid,r,'agreement','P',[this.#log.copy().digest()]);
      }
      v.digest=this.#ack;
    }
    if(k==='plan')v.digest=this.#plan;
    if(['open','left','residue'].includes(k)){
      const id=anchor(L,r).slot;v.commit=m.get(id);m.delete(id);
    }
    if(k==='left'){
      [v.salt,v.guard,v.powers]=[3,2,1].map(i=>m.get(r.slot-i));
      for(let i=1;i<=3;i++)m.delete(r.slot-i);
    }
    if(k==='trial'){
      v.mix=m.get(r.slot-2);v.d=m.get(r.slot-1);
      m.delete(r.slot-2);m.delete(r.slot-1);
      if([v.key,v.anchor,v.trialColumn].every(word))
        v.y=v.anchor^v.trialColumn^mul(v.key,decode(v.d,1)[0]);
      else v.y=null;
    }
    if(k==='proof')v.rho=decode(m.get(r.slot-1),1)[0];
    return v;
  }
  constructor(config,sid){
    assert(Buffer.isBuffer(sid)&&sid.length===32);
    this.#c=config;this.#sid=Buffer.from(sid);this.#next=0;this.#i=0;
    const tag=Buffer.from(P.stats(config).descriptorHash,'hex');
    this.#plan=ro(this.#sid,config.logical[0],'plan','P',[tag]);
  }
  status(){return {frame:this.#next,slot:this.#i,halted:this.#stopped,complete:!this.#stopped&&this.#i===this.#c.logical.length};}
  accept(header,body,local){
    if(this.#stopped||this.#i===this.#c.logical.length)return null;
    const f=this.#c.transport[this.#next],r=this.#c.logical[this.#i];
    if(!f||r.slot!==f.slot||!same(P.head(f),header)||!Buffer.isBuffer(body)||body.length!==f.len){
      this.#stopped=true;return null;
    }
    this.#next++;this.#parts.push(Buffer.from(body));
    if(f.part+1!==r.pieces)return {fragment:true};
    const b=this.#parts.length===1?this.#parts[0]:Buffer.concat(this.#parts);this.#parts=[];
    const L=this.#c.logical;
    try{
      if(!check(L,this.#sid,r,b,this.#state(r,local))){
        this.#stopped=true;return null;
      }
      if(r.tag==='refresh.commit'&&r.sender==='A')this.#before=this.#log.copy().digest();
      if(/^(refresh.commit|refresh.open)$/.test(r.tag))this.#six.push(Buffer.from(header),Buffer.from(b));
      if(r.tag.endsWith('.commit')||['commit','MAC.digest','seal','leftSeal','leftSalt','guardA','representatives','mix','d'].includes(r.tag)
          ||L[r.slot+1]?.check==='proof')this.#pending.set(r.slot,Buffer.from(b));
      if(kind(r)==='proof')this.#pending.delete(r.slot-1);
      for(let j=0,pos=0;j<r.pieces;j++){
        const part=this.#c.transport[r.first+j];
        this.#log.update(P.head(part)).update(b.subarray(pos,pos+part.len));pos+=part.len;
      }
    }catch{this.#stopped=true;return null;}
    this.#i++;return {slot:r.slot,bytes:b};
  }
}
// Concretely implement the six final records from the cut, including ordered
// seeds and all-or-none vector assignment. prevDigest binds the prefix.
function vectorKey(sid,L,x,y){
  return P.name(sid,L[L.length-6],'refresh','P',[32*65536],[x,y]).toString('hex');
}
function finish(config,sid,prefix,packets,raw,program=null){
  assert(prefix.length===32&&raw.length===32*65536);
  const L=config.logical,pivot=L.length-6;
  const history=[],pre=[];
  let mask=null,assignedAt=null,seen=0;
  const fail=()=>({deliver:false,visible:seen,assignedAt});
  if(program)assert(['A','B'].includes(program.corrupt)&&program.seed.length===32&&
      Buffer.isBuffer(program.M)&&program.M.length===raw.length);
  let fixed=null;
  for(let i=0;i<6;i++){
    const r=L[pivot+i],f=config.transport[r.first];
    const disclosed=program&&(program.corrupt==='B'?2:3);
    // Install the complete vector before reading/sending the honest opening,
    // even if the adversary later withholds its own opening.
    if(program&&i===disclosed&&fixed){
      const x=program.corrupt==='A'?fixed:program.seed;
      const y=program.corrupt==='B'?fixed:program.seed;
      const k=vectorKey(sid,L,x,y);
      if(program.pages.has(k))return fail();
      mask=Buffer.from(program.M);program.pages.set(k,Buffer.from(mask));assignedAt=i;
    }
    const p=packets[i];
    if(!p)return fail();
    seen++;
    if(!same(p.header,P.head(f))||!P.parse(r,p.body))return fail();
    const b=Buffer.from(p.body);
    if(program&&i<2){
      if(r.sender===program.corrupt){
        // queriesAtCommit is the simulator's frozen, domain-filtered log.
        const hits=program.queriesAtCommit.filter(x=>x.length===32&&same(ro(sid,r,'seed',r.sender,[x]),b));
        if(hits.length)fixed=Buffer.from(hits[0]);
      }else if(!same(ro(sid,r,'seed',r.sender,[program.seed]),b))return fail();
    }
    if(i===2||i===3){
      if(!check(L,sid,r,b,{commit:pre[i-2]}))return fail();
      if(program&&!same(b,r.sender===program.corrupt?fixed:program.seed))return fail();
    }
    if(i===3&&!program){
      const addr=Buffer.from(vectorKey(sid,L,pre[2],b),'hex');
      mask=crypto.createHash('shake256',{outputLength:raw.length}).update(addr).digest();
    }
    if(i>=4&&!same(b,ro(sid,L[pivot+4],'confirm','P',[prefix,...history])))return fail();
    if(i<4)history.push(Buffer.from(p.header),b);
    pre.push(b);
  }
  if(!mask)return fail();
  const out=Buffer.from(raw);for(let j=0;j<out.length;j++)out[j]^=mask[j];
  return {deliver:true,out,visible:seen,assignedAt};
}
// Single-use boundary for the simulated continuation. Deliberately takes no D, W or true T.
function simulation(config,sid,prefix,C,c,extracted,dummyKey,dummyRaw,submit){
  const {cut}=require('./frozen/close38.cjs');
  assert(extracted.length===65536&&word(c)&&word(dummyKey));
  const M=cut(C,c,extracted,dummyKey,dummyRaw,submit);
  let spent=false;
  return (packets,seed,queriesAtCommit,pages)=>{
    assert(!spent);spent=true;
    const z=finish(config,sid,prefix,packets,dummyRaw,{corrupt:C,M,seed,queriesAtCommit,pages});
    // Never expose the virtual honest share.
    return {deliver:z.deliver,visible:z.visible,assignedAt:z.assignedAt};
  };
}
module.exports={check,kind,anchor,interpolate,ro,Receiver,finish,vectorKey,simulation};
