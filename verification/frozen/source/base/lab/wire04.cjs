'use strict';
// Grammar of a single authenticated, ordered run. No sockets or measurement I/O.
const assert = require('node:assert/strict');
const {trace,validate} = require('./schedule03.cjs');
const {decode,readTau,top,at,vec,mul,plus,times,inverses,encode} = require('./field02.cjs');
const n=65536,N=66048,K=1024,D=229;
const gates=full=>full?[43,14,5,2,1]:[32,16,8,4,2,1];

function schedule(full, sid, onlineOnly=false) {
  assert(/^[A-Za-z0-9_-]{1,96}$/.test(sid) && typeof sid==='string','sid');
  const frames=[], sites=[], seq=new Map();
  let phase,scope='aux',domain='old',index=-1,serial=0;
  const phaseAt=t=>{phase=t; index++;};
  function frame(tag,role,bytes,codec='bytes',check='',site=null) {
    assert(Number.isSafeInteger(bytes) && bytes>0);
    frames.push({scope,phase,tag,role,bytes,codec,check,domain,site,serial:serial++});
  }
  const field=(tag,r,count,codec='field',check='')=>frame(tag,r,count*16,codec,check);
  function site(kind,label,count) {
    const i=seq.get(scope)??0;
    const addr='ScalePSI32/'+sid+'/'+scope+'/';
    const root=kind==='left'?addr+'left/0/'+label+'/':addr+i+'/'+kind+'/'+label+'/';
    if(kind!=='left')seq.set(scope,i+1);
    const a={root,kind,label,count,scope,domain,blocks:kind==='joint'?Math.ceil(count/2):0};
    sites.push(a);return a;
  }
  function joint(label,count) {
    const a=site('joint',label,count), plain=label==='poly',pre=plain?'':label+'.';
    for(const r of [0,1])frame(pre+'commit',r,32,'digest','',a);
    for(const r of [0,1])frame(pre+(plain?'reveal':'open'),r,32,'seed',r?'joint':'',a);
  }
  function seal(label,count) {
    const a=site('residue',label,count);
    if(scope==='online')phase='seal/'+index;
    for(const r of [0,1])frame('MAC.digest',r,32,'digest','',a);
    if(scope==='online')phase='salt/'+index;
    for(const r of [0,1])frame('MAC.salt',r,32,'salt',r?'residue':'',a);
  }
  function proof(who,owner,d=34) {
    const batch=who==='mul'||who==='indices';
    field(who+(batch?'.rho':'.fold'),1-owner,1);
    field(who+'.response',owner,d,'response','proof');
  }
  const left=new Map();
  if(!onlineOnly) {
    const events=trace(full);
    validate(events,full);
    for(const e of events) {
      const {kind,stage,m,h,i}=e;
      if(kind==='transfer'){
        phase='rekey';
        if(stage==='copies'){
          domain='output';field('exportQ',0,n);
          for(const r of [0,1])frame('exportBit',r,n/8,'bits');
        }
        if(stage==='hide')for(const r of [0,1])field('exportHide',r,1);
        if(stage==='eta')joint('export',1);
        if(stage==='open')for(const r of [0,1])field('exportOpen',r,1);
        if(stage==='oldCheck'){domain='old';seal('exportOld',2);}
        if(stage==='newCheck'){domain='output';seal('exportNew',2);}
      }
      if(kind==='supply'){
        domain=e.domain==='internal'?'old':'output';phase='auxiliary/'+domain;
        if(stage==='rot'){
          frame('choice',1,77*m,'adapter');frame('adjust',0,154*m,'adapter');
        }
        if(stage==='blindB')field('blindB',1,m);
        if(stage==='v')joint('shiftA',2*m);
        if(stage==='blindA')field('blindA',0,2*m);
        if(stage==='u')joint('shiftB',m);
        if(stage==='bind4')for(const [tag,r,t] of [['a',0,2],['s',0,2],['t',1,2],['b',1,1]])
          field('mul'+tag,r,t*m);
        if(stage==='lambda')joint('mulcoin',1);
        if(stage==='z')field('multopen',0,m);
        if(stage==='guard')seal('mulraw',2*m);
      }
      if(kind==='batch'){
        if(e.id.startsWith('route/'))frame('controls',0,n/8,'bits');
        for(const r of [0,1]){field('mullocal',r,h);proof('mul',r,2);}
        field('muldx',0,2*h);field('muldy',1,2*h);seal('muldiff',4*h);
        if(e.decode){for(const r of [0,1])field('decode',r,h);seal('decode',h);}
      }
      if(kind==='index'){field('indices',0,n);proof('indices',0,2);}
      if(kind==='main'){
        scope='main'+i;phase=stage;domain='old';
        const cap=h-1, reps=cap*Math.ceil(D/2),corr=cap*(D-1);
        switch(stage){
          case 'trees':
            frame('swap',1,15*D,'adapter');
            frame('tree',0,(31*112+15*(h+1))*D,'adapter');break;
          case 'b/key':field('b',1,D);field('keyShare',1,1);break;
          case 'project':joint('left',D*h);break;
          case 'seal':
            left.set(i,site('left',[i,D,cap].join('/'),D+reps+corr));
            frame('leftSeal',0,32,'digest','',left.get(i));break;
          case 'shift':joint('right',D);break;
          case 't0':field('t0',1,h*D);break;
          case 'open':
            frame('leftSalt',0,32,'salt','',left.get(i));field('guardA',0,D);
            field('representatives',0,reps);field('correction',0,corr,'field','left');break;
          case 's/inverse':field('s',0,h*D);field('inverse',0,cap);break;
          case 'lambda':joint('raw',1);break;
          case 'z':field('maskedFold',0,D);break;
          case 'guard':seal('column',2*D);break;
          case 'power':proof('powers',0,2);break;
          default:assert.fail(stage);
        }
      }
    }
  }
  scope='online';domain='old';
  phaseAt('input');for(const r of [0,1])field('input',r,n,'offset');
  phaseAt('hash');joint('poly',n);
  phaseAt('routes');frame('tau',0,17*N/8,'tau');field('ratio',0,N,'ratio');
  for(const tag of ['hash','weights','quotient'])
    for(const r of [0,1])field(tag,r,tag==='quotient'?2:r?n:N);
  phaseAt('coefficient');field('coeff',1,K*D);
  phaseAt('point');for(const r of [1,0])field('alpha',r,3,'point');
  phaseAt('boundary');
  for(const r of [0,1])for(const tag of ['den','sum','weighted'])field(tag,r,(r?n:N)/32);
  for(const side of ['left','right'])field('routing.'+side,0,N/32);
  field('roots.left',1,K/32);field('roots.right',1,2*n/32);
  phaseAt('prove/alice');proof('Alice',0);
  phaseAt('prove/bob');proof('Bob',1);
  if(!full){phaseAt('projectBits');joint('projection',1);}
  function opening(t,label,count,word=false){
    phaseAt(t);
    for(const r of [0,1])frame(label,r,word?16*count:count/8,word?'field':'bits');
    seal(label,count);
  }
  opening('entrance','entry',N,true);
  gates(full).forEach((g,i)=>opening('zeroLayer/'+i,'gate'+(i+1),g*N));
  phaseAt('returnBits');frame('flag',0,N/8,'bits');field('returnPoint',1,2);
  for(const side of ['left','right'])field('returnCheck.'+side,0,N/32);
  phaseAt('returnProof');proof('Return',0);
  opening('finalDiff','last',n);
  phase='refresh';joint('refresh',2*n);
  return {frames,sites};
}

function parse(f,m) {
  for(const k of ['serial','scope','role','tag'])assert.equal(m[k],f[k],k);
  const b=m.body;
  assert(Buffer.isBuffer(b)&&b.length===f.bytes,'length');
  switch(f.codec){
    case 'tau': return readTau(b,N,17);
    case 'offset':case 'ratio':return decode(b,f.bytes/16,f.codec);
    case 'point':assert(b[15]&128,'point');return decode(b,3);
    case 'field':case 'response':return decode(b,f.bytes/16);
    case 'bits':case 'adapter':case 'bytes':case 'digest':case 'salt':case 'seed':return Buffer.from(b);
    default:assert.fail(f.codec);
  }
}
const xor=(a,b)=>{
  assert.equal(a.length,b.length);
  const out=Buffer.alloc(a.length);
  for(let j=0;j<a.length;j++)out[j]=a[j]^b[j];
  return out;
};
function input(offset,pad){
  decode(pad,n,'offset');decode(offset,n,'offset');
  return xor(offset,pad);
}
function legal(keys) {
  const x=decode(keys,n,'offset');
  return x.every(v=>v>1n&&v<top) && new Set(x).size===n;
}

// Execute a finite test tape. A reached gate needs an explicit local decision.
// No decision before a scheduled check, and no generation of a suffix on stop.
function run(frames,corrupt,pad,step,verify,onFrame=()=>{}) {
  assert(corrupt===0||corrupt===1);
  const history=[];
  let bound=null,submitted=false;
  const stop=why=>({history,bound,submitted,live:false,why});
  for(const f of frames) {
    if(f.phase==='refresh'&&!submitted) {
      if(!bound||!legal(bound))return stop('request');
      submitted=true;
    }
    const m=step(f,history);
    if(m===null){history.push({expected:f.serial,refusal:true});return stop('refusal');}
    const event={scope:m.scope,serial:m.serial,tag:m.tag,role:m.role,
      body:Buffer.isBuffer(m.body)?Buffer.from(m.body):m.body};
    history.push(event);
    try {parse(f,event);} catch(err) {
      if(err.code!=='ERR_ASSERTION')throw err;
      return stop('format');
    }
    if(f.phase==='input' && f.role===corrupt) {
      assert.equal(bound,null);
      bound=input(event.body,pad);
    }
    onFrame(f,event);
    if(f.check && verify(f,history,bound) !== true)return stop(f.check);
  }
  return {history,bound,submitted,live:true};
}

// Coordinates are values at 0,...,d, plus the reconstructed monomial coefficients.
// No secret verifier point is used to construct either polynomial.
const cache=new Map();
function interpolate(ys) {
  const m=ys.length;
  if(!cache.has(m)){
    const xs=vec(m,BigInt),basis=xs.map(x=>xs.reduce((p,t)=>t===x?p:times(p,[t,1n]),[1n]));
    const inv=inverses(basis.map((p,j)=>at(p,xs[j])));
    cache.set(m,basis.map((p,j)=>p.map(c=>mul(c,inv[j]))));
  }
  return cache.get(m).reduce((p,r,j)=>plus(p,r.map(c=>mul(c,ys[j]))),[0n]);
}
function responseDiff(bytes,d,evaluate) {
  assert(d===2||d===34);
  const R=interpolate(decode(bytes,d));
  const P=interpolate(vec(d+1,j=>evaluate(BigInt(j))));
  const diff=plus(P,R);
  assert(diff.length<=d+1);
  return {P,R,diff,reference:diff.every(x=>!x),actual:k=>at(diff,k)===0n};
}
function honestResponse(c,value,mask) {
  assert(mask.length===33||mask.length===1);
  const p=plus([value],times([c,1n],mask));
  return encode(vec(mask.length+1,j=>at(p,BigInt(j))));
}
module.exports={schedule,parse,xor,input,legal,run,responseDiff,honestResponse};
