'use strict';
// Canonical ordered full-mode profile. Generates descriptors, not secret data.
const fs=require('node:fs'), {createHash}=require('node:crypto'), a=require('node:assert/strict');
const {demand,tail,quote}=require('./source/v36/final10.cjs');
const {generatePlan}=require('./source/lab/plan09.cjs');
const {schedule}=require('./source/base/lab/wire04.cjs');
const {after}=require('./source/v36/wire09.cjs');
const {readTau}=require('./source/base/lab/field02.cjs');
const MAX=4194304, K=1024, versions='ScalePSI38.full.13.s80',n=65536;
const other=s=>s==='A'?'B':'A',split=(s)=>s.split('/').at(-1);
function config(){
  const {items,spaces}=demand(), {blocks,ws,frames}=generatePlan(items,spaces,13,{single:262144});
  const g=new Map(),logical=[],addrSeen=new Set(),uses=new Set();
  function claim(id,h,m){
    const t=g.get(id)||{id,h,m:0};
    a.equal(t.h,h);a(m>0&&m%8===0);
    const offset=t.m;t.m+=m;g.set(id,t);return offset;
  }
  for(const b of blocks){
    a(!addrSeen.has(b.path));addrSeen.add(b.path);
    a.equal(claim('inner/'+b.path,b.H,b.g*(b.kind==='bit'?128:248)),0);
    const at=claim('anchor/'+b.keyID,b.V,128);
    const label=b.keyID+'/'+at;
    a(!uses.has(label));uses.add(label);
    if(b.keyID.startsWith('omega/'))a(b.g===2&&b.auth);
  }
  const ids=[...g.values()];
  a.deepEqual([ws.length,blocks.length,ids.length],[1048,1971,3562]);
  const columns=ids.reduce((v,b)=>v+b.m,0);a.equal(columns,538408);
  function emit(phase,scope,tag,sender,bytes,type='opaque',check='',extra={}){
    a(['A','B'].includes(sender)&&Number.isSafeInteger(bytes)&&bytes>0);
    const r={slot:logical.length,phase,scope,tag,sender,bytes,type,check,...extra};
    logical.push(r);return r;
  }
  const reg=(scope,tag,h,bytes,type,check,extra)=>emit(0,scope,tag,h,bytes,type,check,extra);
  for(const h of 'AB')reg('graph','plan',h,32,'digest','plan');
  const L=208,s=80,cap=131072;
  let baseCount=0;
  function audit(scope,H,m){
    reg(scope,'G',H,(m+s)/8,'matrix');
    reg(scope,'proof',other(H),(L+1)*s/8,'syndrome','audit');
    reg(scope,'D',H,42,'matrix');
  }
  for(const S of 'AB'){
    const count=L*ids.filter(g=>g.h===S).length, H=other(S);
    for(let j=0;j<count;j+=cap){
      const m=Math.min(cap,count-j),scope='base/'+baseCount++;
      reg(scope,'keys',H,66*L,'points','canonical points',{stride:33});
      reg(scope,'correction',S,(33+(m+s)/8)*L,'mixedPoints','canonical points',{stride:33+(m+s)/8});
      audit(scope,H,m);
    }
  }
  a.equal(baseCount,6);
  for(const [i,{id,h,m}] of ids.entries()){
    const scope='top/'+i;
    reg(scope,'correction',other(h),L*(m+s)/8,'bytes','freeze branches',{id});
    audit(scope,h,m);
  }
  for(const [h,t] of [['A','commit'],['B','y'],['A','x']])
    reg('post',t,h,32,t==='commit'?'digest':'seed',t==='x'?'open':'');
  for(const h of 'AB')reg('post','confirm',h,32,'digest','agreement');
  const fresh=frames.filter(x=>!x.tag.includes('/fixed/'));
  for(const x of fresh){
    const t=split(x.tag),scope=x.tag.slice(0,-(t.length+1))||'ports';
    const checkpoint=({code:'syndrome',path:'lock paths',fold:'fold',digest:'trial',answer:'trial answer',
      open:scope.startsWith('r6/')?'restriction':'open',ports:'agreement'})[t]||'';
    emit(1,scope,t,x.role,x.len,'bytes',checkpoint);
  }
  const all=schedule(true,'profile38').frames;
  let single=false,idx=0,singleCount=0;
  for(const r of all){
    const {scope,phase,tag:t,role:i,codec:type}=r,H='AB'[i];
    let size=r.bytes, check=r.check;
    if(scope==='aux'){
      const output=phase==='auxiliary/output',m=output?n:1103712;
      if(t==='controls'||output&&t==='mullocal'&&i===0){single=true;singleCount++;}
      if(t==='indices')idx++;
      if(t==='choice')size=15*m;
      if(t==='adjust')size=464*m;
      if(['blindB','mulb','multopen'].includes(t))size=16*m;
      if(['blindA','mula','muls','mult'].includes(t))size=32*m;
      if(single&&((['mullocal','mul.response'].includes(t)&&i===1)||(t==='mul.rho'&&i===0)))continue;
      if(single&&['muldx','muldy'].includes(t))size/=2;
      if(idx===1&&t.startsWith('indices'))continue;
      if(t==='muldy')single=false;
    }else if(scope!=='online'){
      if(t==='keyShare'&&scope!=='main0')continue;
      if(t==='representatives')size=(Number(scope.slice(4))<512?65:64)*229*16;
    }
    if(t==='MAC.salt')check='peer residue';
    if(t.endsWith('.open')||t==='reveal')check='peer opening';
    const online=scope==='online';
    if(online&&t==='input'&&i===0)
      for(const h of 'AB')emit(2,'prepared','confirm',h,32,'digest','agreement');
    emit(online?3:2,scope,t,H,size,type,check,{part:phase,domain:r.domain});
  }
  a.deepEqual([singleCount,idx],[34,33]);
  for(const h of 'AB')emit(3,'deliver','confirm',h,32,'digest','agreement');
  const transport=[];
  for(const r of logical){
    r.first=transport.length;r.pieces=Math.ceil(r.bytes/MAX);
    for(let j=0;j<r.pieces;j++)transport.push({no:transport.length,slot:r.slot,
       sender:r.sender,part:j,len:Math.min(MAX,r.bytes-MAX*j)});
  }
  return {logical,transport,ids,blocks,ws};
}
function head(f){
  const b=Buffer.alloc(12);b.writeUInt32BE(f.no);b.writeUInt32BE(f.sender.charCodeAt(0),4);
  b.writeUInt32BE(f.len,8);return b;
}
function enc32(x){a(Number.isSafeInteger(x)&&x>=0&&x<=0xffffffff);const b=Buffer.alloc(4);b.writeUInt32BE(x);return b;}
function name(sid,r,purpose,h,coordinates=[],extra=[]){
  a(Buffer.isBuffer(sid)&&sid.length===32&&/^[a-zA-Z0-9_-]+$/.test(purpose)&&['A','B','P'].includes(h));
  const fields=[Buffer.from(versions),sid,enc32(r.slot),Buffer.from(purpose),Buffer.from(h),enc32(coordinates.length),
    ...coordinates.map(enc32),enc32(extra.length),...extra];
  return Buffer.concat(fields.flatMap(x=>{a(Buffer.isBuffer(x));return [enc32(x.length),x]}));
}
// Canonical compressed encodings in prime-order P-256, including the one zero convention.
const p=(1n<<256n)-(1n<<224n)+(1n<<192n)+(1n<<96n)-1n;
const b256=0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604bn;
function pp(x,k){let r=1n;while(k){if(k&1n)r=r*x%p;x=x*x%p;k>>=1n;}return r;}
function point(b){
  if(b.length!==33)return false;
  if(!b[0])return b.every(c=>c===0);
  if(b[0]!==2&&b[0]!==3)return false;
  const x=BigInt('0x'+b.subarray(1).toString('hex'));if(x>=p)return false;
  const y2=(x*x%p*x+3n*p-3n*x+b256)%p;
  return pp(y2,(p-1n)/2n)===1n;
}
function parse(r,v){
  if(!Buffer.isBuffer(v)||v.length!==r.bytes)return false;
  if(r.type==='points'||r.type==='mixedPoints'){
    for(let j=0;j<v.length;j+=r.stride)if(!point(v.subarray(j,j+33)))return false;
  }
  if(r.type==='point')return (v[15]&128)!==0;
  if(r.type==='offset')for(let j=15;j<v.length;j+=16)if(v[j]&128)return false;
  if(r.type==='ratio')for(let j=0;j<v.length;j+=16)if(v.subarray(j,j+16).every(x=>!x))return false;
  if(r.type==='tau'){try{readTau(v,66048,17);}catch{return false;}}
  return true;
}
function stats(c){
  const {logical:rows,transport:T,blocks,ids,ws}=c;
  const phases=Array.from({length:4},(_,phase)=>{
    const sub=rows.filter(r=>r.phase===phase),body=sub.reduce((n,r)=>n+r.bytes,0);
    const frames=sub.reduce((n,r)=>n+r.pieces,0);
    return {phase,records:sub.length,frames,body,wire:body+12*frames};
  });
  a.equal(phases[0].wire,48781109);
  const older=after(),measured=tail();
  a.equal(phases[2].body-64,measured.conversion);
  a.equal(phases[3].body-64,measured.online);
  a.equal(phases[2].frames,older.conversion.frames);
  a.equal(phases[3].frames,older.online.frames);
  const headerDigest=createHash('sha256'),names=new Set();
  for(const f of T){
    const h=head(f);a.equal(h.readUInt32BE(),f.no);a.equal(h.readUInt32BE(4),f.sender.charCodeAt(0));
    a.equal(h.readUInt32BE(8),f.len);a(f.len>0&&f.len<=MAX);headerDigest.update(h);
    const r=rows[f.slot];a.equal(r.first+f.part,f.no);a.equal(r.sender,f.sender);
  }
  const sid=Buffer.alloc(32);
  for(const r of rows){
    const key=name(sid,r,'frame',r.sender).toString('hex');
    a(!names.has(key));names.add(key);a.equal(r.bytes,(r.pieces-1)*MAX+T[r.first+r.pieces-1].len);
  }
  const pos=t=>rows.filter(r=>r.tag===t&&(t!=='commit'||r.phase===3)).map(r=>r.slot);
  const cuts=['keyShare','b','left.commit','leftSeal','right.commit','t0','leftSalt','correction',
    'input','commit','Alice.fold','Bob.response','flag','returnPoint','Return.response','last','refresh.commit','refresh.open'];
  const cutTable={};
  for(const k of cuts){const v=pos(k);a(v.length);cutTable[k]=[v.length,v[0],v.at(-1)];}
  for(const [k,v] of [['b','left.commit'],['leftSeal','right.commit'],['t0','leftSalt'],
    ['input','commit'],['flag','returnPoint'],['Return.response','last'],['last','refresh.commit']])
    a(cutTable[k][2]<cutTable[v][1],k+' preceding '+v);
  for(const tag of ['b','leftSeal','t0','leftSalt'])a.equal(pos(tag).length,K);
  a.equal(pos('keyShare').length,1);
  const pivot=pos('refresh.commit')[0];
  a.equal(rows[pivot-1].tag,'MAC.salt');a.equal(rows[pivot-1].sender,'B');
  a.deepEqual(rows.slice(pivot).map(r=>r.sender+r.tag),
    ['Arefresh.commit','Brefresh.commit','Arefresh.open','Brefresh.open','Aconfirm','Bconfirm']);
  return {version:versions,logical:rows.length,frames:T.length,blocks:blocks.length,windows:ws.length,
    groups:ids.length,phases,wire:phases.reduce((s,r)=>s+r.wire,0),cutTable,pivot,
    descriptorHash:createHash('sha256').update(JSON.stringify(rows)).digest('hex'),
    headersHash:headerDigest.digest('hex'),v36Projection:quote(262144,13,measured).fixed};
}
module.exports={config,stats,parse,point,head,name,MAX};
if(require.main===module){
  const c=config(),r=stats(c);
  console.log(r);
  if(process.argv.includes('--record'))fs.writeFileSync('plan38.json',JSON.stringify(r,null,2)+'\n',{flag:'wx'});
  if(process.argv.includes('--check'))a.deepEqual(r,require('./plan38.json'));
}
