'use strict';
// Complete physical-size receiver fixture. Synthetic local verification columns.
// Does not generate the private preprocessing states or run the parties over a network.
const assert=require('node:assert/strict'),crypto=require('node:crypto');
const P=require('./frozen/plan38.cjs'),F=require('./frozen/source/base/lab/field02.cjs');
const {kind,anchor,Receiver,check,ro,interpolate}=require('./receiver43.cjs');
const sid=Buffer.alloc(32,117),cfg=P.config(),L=cfg.logical,meta=P.stats(cfg),z=Buffer.alloc(32);
assert.deepEqual(meta,require('./frozen/plan38.json'));
const M=new Receiver(cfg,sid),counts={},zero=n=>Buffer.alloc(n);
const log=crypto.createHash('sha256'),latest=new Map(),six=[];
let ack,before,bodyBytes=0,frame=0;
const cached=new Map();
const zeros=m=>{if(!cached.has(m))cached.set(m,Array(m).fill(0n));return cached.get(m);};
function witness(r){
  if(r.bytes===32){
    const m=r.tag==='powers.response'?(Number(r.scope.slice(4))<512?65:64)*229:L[r.slot-2].bytes/16;
    return {key:43n,x:zeros(m),y:zeros(m),z:zeros(m),masks:[0n]};
  }
  const m=r.tag==='Bob.response'?65536:66048;
  return {key:0n,masks:zeros(33),t:1n<<127n,point:0n,xi:0n,L:zeros(65536),
    values:zeros(m),weights:zeros(m),hash:zeros(m),lo:zeros(m),hi:zeros(m),quotient:zeros(2),
    den:zeros(m/32),sum:zeros(m/32),weighted:zeros(m/32),
    left:zeros(m===65536?32:2064),right:zeros(m===65536?4096:2064),
    coeff:zeros(1024*229),sigma:zeros(66048),bits:zeros(66048),flag:zeros(66048),
    inputs:zeros(65536),tau:Array.from({length:66048},(_,i)=>i)};
}
const clear=Buffer.alloc(4194304);
function fixture(r){
  const mode=kind(r);
  let w={},b=null;
  counts[mode]=(counts[mode]||0)+1;
  if(['left','open','residue'].includes(mode))anchor(L,r);
  if(mode==='plan')b=ro(sid,L[0],'plan','P',[Buffer.from(meta.descriptorHash,'hex')]);
  if(mode==='audit')w={choices:0n,syn:Array(208).fill(0n)};
  if(mode==='syndrome')w={delta:0n,tags:Array(r.bytes/1935).fill(Array(120).fill(0n))};
  if(mode==='fold'){
    const g=Number(r.scope.split('/').at(-2));
    w=r.scope.includes('/b9/')?{holes:zero(16*g),expected:zero(128*g*24)}:
      {holes:zero(31*g),expected:zero(31*g*64)};
  }
  if(mode==='trial'){
    b=ro(sid,r,'trial',r.sender,[zero(L[r.slot-2].bytes),zero(16),zero(16)]);
    w={key:31n,anchor:0n,trialColumn:0n};
  }
  if(mode==='trial answer')w={y:0n};
  if(mode==='restriction')w={key:12n,ver:Array(128).fill(0n)};
  if(mode==='residue')w={v:[0n]};
  if(mode==='proof')w=witness(r);
  if(r.tag==='MAC.digest')b=ro(sid,r,'residue',r.sender,[z,zero(16)]);
  if(r.tag==='leftSeal'){
    const ix=66414+17*Number(r.scope.slice(4));
    assert.equal(L[ix].scope,r.scope);
    b=ro(sid,r,'left','A',L.slice(ix,ix+4).map(t=>zero(t.bytes)));
  }
  if(r.tag==='commit'||r.tag==='seal'||r.tag.endsWith('.commit'))b=ro(sid,r,'seed',r.sender,[z]);
  if(r.type==='ratio'){b=zero(r.bytes);for(let i=0;i<r.bytes;i+=16)b[i]=1;}
  if(r.type==='point'){b=zero(r.bytes);b[15]=128;}
  if(r.type==='tau')b=F.packTau(Array.from({length:66048},(_,i)=>i),17);
  if(r.tag==='refresh.commit'&&r.sender==='A')before=log.copy().digest();
  if(mode==='agreement'){
    if(r.sender==='A')ack=r.scope==='deliver'?ro(sid,r,'confirm','P',[before,...six]):
        ro(sid,r,'agreement','P',[log.copy().digest()]);
    b=ack;
  }
  if(b)assert.equal(b.length,r.bytes);
  return {w,b};
}
for(const r of L){
  const {w,b}=fixture(r);
  for(let i=0;i<r.pieces;i++){
    const f=cfg.transport[frame++],h=P.head(f),p=b?b.subarray(i*P.MAX,i*P.MAX+f.len):clear.subarray(0,f.len);
    assert.equal(f.slot,r.slot);
    const v=M.accept(h,p,w);
    assert(v,'receiver stopped at '+JSON.stringify([r.slot,r.scope,r.tag,kind(r)]));
    if(i+1===r.pieces)assert.equal(v.slot,r.slot);else assert(v.fragment);
    if(r.tag.startsWith('refresh.'))six.push(h,p);
    bodyBytes+=p.length;log.update(h).update(p);
  }
}
assert.deepEqual(M.status(),{frame:84085,slot:83909,halted:false,complete:true});
assert.equal(M.accept(z,z,{}),null);
const total=bodyBytes+12*frame;
assert.equal(total,4584085628);
for(const d of [2,34]){
 const coef=Array.from({length:d},(_,i)=>BigInt(i*i+8));
 const evalAt=k=>coef.reduce((a,v)=>F.mul(a,k)^v,0n);
 const y=Array.from({length:d},(_,i)=>evalAt(BigInt(i)));
 for(const x of [0n,1n,BigInt(d-1),43n,1n<<127n])assert.equal(interpolate(y,x),evalAt(x));
 const row=L.find(r=>kind(r)==='proof'&&r.bytes===16*d);
 const p=F.encode(y),context={...witness(row),key:43n,rho:0n,masks:Array(d-1).fill(0n)};
 context.masks[0]=evalAt(43n)^require('./constraints43.cjs').target(L,row,context);
 assert(check(L,sid,row,p,context));assert(!check(L,sid,row,p,{}));
 p[0]^=1;assert(!check(L,sid,row,p,context));
}
console.log(JSON.stringify({bodyBytes,total,counts,frame,records:L.length,digest:log.digest('hex')}));
