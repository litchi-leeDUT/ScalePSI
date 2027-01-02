'use strict';
// Experimental *local* projections of the field port. H gets (v,t)=(r,m),
// V gets (0,K). The dense fallback still pays 128 checked columns per line.
const {randomBytes,createHash,timingSafeEqual}=require('node:crypto');
const {encode,decode,mul,Q}=require('../base/lab/field02.cjs');
const {recipe,bank}=require('../base/lab/ports09.cjs');
const {extend,correlated}=require('../base/lab/ot09.cjs');
const {requireOK:check}=require('../base/lab/config05.cjs');
const {fixed}=require('./fixed01.cjs');
const peer=r=>r==='A'?'B':'A';
const fresh=()=>decode(randomBytes(16),1)[0];
const valid=x=>typeof x==='bigint'&&x>=0n&&x<Q;
const sha=(addr,...xs)=>{
  const h=createHash('sha256').update(addr);
  for(const x of xs)h.update(x);
  return h.digest();
};
const adjusted=(w,e)=>({v:w.v,t:w.t^mul(e,w.v)});

// Random s -> pre-existing k. Last VOLE and a separate reference W(k)
// are consumed even on refusal. H sends the digest FIRST. V returns the
// check word only on a match. No release of any usable row before success.
async function align(io,id,V,key,s,rows,anchor,chunk=0){
  const H=peer(V),verify=io.role===V;
  check(/^(old|new)$/.test(id)&&['A','B'].includes(V)&&
    rows.length>=2&&/^[0-9a-f]{64}$/.test(io.sid)&&io.phase===1,'alignment shape');
  check(verify?valid(key)&&valid(s):key===undefined&&s===undefined,'scalar visibility');
  const raw=rows.at(-1);
  for(const w of [raw,anchor])check(w&&valid(w.v)&&valid(w.t)&&(!verify||w.v===0n),'sacrifice');
  check(Number.isSafeInteger(chunk)&&chunk>=0,'chunk address');
  const tag='vf/'+id+'/'+V+'/'+chunk+'/';
  const addr='ScalePSI36/field-match/'+io.sid+'/'+tag+rows.length+'/';
  async function word(name,p,x){
    return decode(await io.frame(tag+name,p,16,p===io.role?encode([x]):null),1)[0];
  }
  const e=await word('e',V,verify?s^key:undefined);
  const d=await word('d',H,raw.v^anchor.v);
  const y=raw.t^anchor.t^(verify?mul(key,d):mul(e,raw.v));
  const token=sha(addr,encode([e,d,y]));
  const sent=await io.frame(tag+'digest',H,32,verify?null:token);
  if(verify)check(timingSafeEqual(sent,token),'field anchor digest');
  const answer=await word('answer',V,y);
  check(answer===y,'field anchor answer');
  return rows.slice(0,-1).map(w=>verify?w:adjusted(w,e));
}

// Separate sub-session and wire names even though fixed01 calls its
// internal hash prefix "old". A sender sees its own target only.
function scoped(io,id){
  const prefix='v2/'+id+'/';
  return {role:io.role,peer:io.peer,phase:io.phase,
    sid:sha('ScalePSI36/sub/'+io.sid+'/'+prefix).toString('hex'),
    frame:(t,...args)=>io.frame(prefix+t,...args),agree:t=>io.agree(prefix+t)};
}
async function dense(io,id,V,count,delta){
  const pool=await fixed(scoped(io,id),V,128*count,delta);
  const out=pool.take(count,128);pool.exhaust();
  return out;
}

// An authenticated address and an auxiliary long scalar have incompatible
// types. The second pair of long instances is independent of the first.
function session(io,key,omega,mode='direct',backend=dense,limit=7031){
  check(['direct','checked'].includes(mode)&&valid(key)&&valid(omega),'field mode');
  check(Number.isSafeInteger(limit)&&limit>=2,'batch limit');
  const used=new Set(),spent=new WeakSet();
  return async function batch(label,V,count,anchor){
    const [id,who,space]=label.split('/');
    const auth=/^(old|new)\/[AB]\/field$/.test(label);
    const long=/^(old|new)\/(alpha|beta)$/.test(label);
    check(io.phase===1&&Number.isSafeInteger(count)&&count>0&&
      ((auth&&space==='field'&&V===peer(who))||(long&&V===(who==='alpha'?'A':'B'))),'field address');
    check(!used.has(label),'spent field batch');used.add(label);
    const mine=io.role===V,convert=auth&&mode==='checked';
    const target=mine&&auth?(id==='old'?key:omega):undefined;
    const delta=mine&&long?fresh():target;
    const anchors=Array.isArray(anchor)?anchor:[anchor];
    const step=limit-Number(convert),chunks=Math.ceil(count/step);
    check(convert?anchors.length===chunks&&anchors.every(Boolean):anchor===undefined,'field anchor');
    if(convert)for(const w of anchors){
      check(!spent.has(w),'spent anchor');spent.add(w);
    }
    const out=[];
    for(let j=0;j<chunks;j++){
      const n=Math.min(step,count-j*step)+Number(convert);
      const s=mine&&convert?fresh():delta;
      const rows=await backend(io,id+'/'+(auth?mode:who)+'/'+j,V,n,s);
      check(rows.length===n&&rows.every(w=>valid(w.v)&&valid(w.t)&&(!mine||w.v===0n)),'field projection');
      const block=convert?await align(io,id,V,target,s,rows,anchors[j],j):rows;
      for(const w of block)out.push(w);
    }
    if(long)return {rows:out,delta};
    return bank(out);
  };
}

const oldNarrow=x=>/^old\/[AB]\/(bit|key127)$/.test(x.label);
async function generate(io,n,key,omega,mode){
  const plan=recipe(n),rot={},bits={},local={},raw={};
  const take=session(io,key,omega,mode),extra=mode==='checked'?128:0;
  // One disposable old anchor from the bit pool and one new anchor from
  // the retained output ROT path per direction in checked mode.
  for(const V of ['A','B']){
    let a=extra,b=extra;
    for(const x of plan)if(x.sender===V&&x.width!==128){
      if(oldNarrow(x))b+=x.count*x.width;
      else a+=x.count*(x.width||1);
    }
    rot[V]=await extend(io,V,a);
    bits[V]=await fixed(scoped(io,'old/bits'),V,b,V===io.role?key:undefined);
  }
  for(const x of plan){
    const {label,sender:V,count,width}=x;
    if(!width){raw[label]=rot[V].take(count);continue;}
    if(width===128){
      if(!label.endsWith('/field'))raw[label]=await take(label,V,count);
      else{
        let anchor;
        if(extra)anchor=label.startsWith('old/')?bits[V].take(1,128)[0]:
          (await correlated(io,rot[V],V,'anchor/'+V,1,128,io.role===V?omega:undefined))[0];
        local[label]=await take(label,V,count,anchor);
      }
    }else if(oldNarrow(x))local[label]=bank(bits[V].take(count,width));
    else{
      check(label==='tree0'||/^new\/[AB]\/(bit|key127)$/.test(label),'unknown port');
      const delta=io.role!==V?undefined:label==='tree0'?fresh():omega;
      const rows=await correlated(io,rot[V],V,label,count,width,delta);
      if(label==='tree0')raw[label]={rows,delta};else local[label]=bank(rows);
    }
  }
  for(const V of ['A','B']){rot[V].exhaust();bits[V].exhaust();}
  return {
    lines:(id,p,space,m)=>local[id+'/'+p+'/'+space].take(m),
    port(label){
      check(Object.hasOwn(raw,label),'spent port');
      const x=raw[label];delete raw[label];return x;
    },
    exhaust(){
      for(const b of Object.values(local))b.exhaust();
      check(!Object.keys(raw).length,'unused port');
    }
  };
}
module.exports={adjusted,align,scoped,dense,session,generate};
