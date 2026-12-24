'use strict';
// Real frozen plan, cursor, registration and translation helpers. Deterministic
// algebra fixtures are for indexing and equations only. Not a network run.
const a=require('node:assert/strict'), crypto=require('node:crypto');
const plan=require('./frozen/plan38.cjs'), p=plan.config(), report=plan.stats(p);
const base='./frozen/source/candidate/', lab=base+'wired/lab/';
const {windows}=require(lab+'filter09.cjs'), {cursor}=require(lab+'fixed01.cjs');
const {mul,encode,decode}=require(base+'wired/base/lab/field02.cjs');
const {project,setRow}=require(lab+'barrier07.cjs');
const {demand}=require('./frozen/source/v36/final10.cjs'),dem=demand();
a.equal(report.descriptorHash,'23cc55c65fb3beabea78f9e81f0aa0e37e32291fbbb804336faa497d355cbb04');
a.deepEqual(p.ws,windows(dem.items,13,{single:262144}));
a.equal(p.ws.length,1048);a.equal(p.blocks.length,1971);a.equal(p.ids.length,3562);
const distinct=new Set(), ends=new Map(), scopes=new Map(), shift=new Map(), starts=new Map();
const roles={A:{one:0,two:0,honestRows:0},B:{one:0,two:0,honestRows:0}};
const schedule=[], bank=new Map(), cols=new Map(), other=x=>x==='A'?'B':'A';
let at=14285;
function take(scope,names) {
 for(const id of names.split(' ')){
   const row=p.logical[at];
   a.equal(row.slot,at++);a.equal(scope,row.scope);a.equal(row.sender+row.tag,id);
 }
}
function reserve(id,n){const offset=starts.get(id)||0;starts.set(id,offset+n);return offset;}
const byteCuts={old:[],new:[]};
for(const [w,blocks] of p.ws.entries()){
  for(const b of blocks){
    const {H,V,scalar,g,kind,keyID,name,n,path}=b;
    a.equal(other(H),V);a.equal(g,scalar==='omega'?2:1);
    if(b.auth)a.equal(keyID,scalar+'/'+V);
    else if(b.rot)a.equal(keyID,name+'/'+b.j);
    else a.equal(keyID,name);
    a(!distinct.has(path));distinct.add(path);
    a.equal(ends.get(name)||0,b.at);ends.set(name,b.at+n);
    if(b.rot && b.at%248)byteCuts[name.split('/')[0]].push(b.at%248);
    const count=(kind==='bit'?128:248)*g,inner='inner/'+path,anchor='anchor/'+keyID;
    const i0=reserve(inner,count),a0=reserve(anchor,128);a.equal(i0,0);
    const scope='v2/'+path+(kind==='bit'?'/b9/':'/p3/')+H+'/'+g+'/'+(kind==='bit'?13:0);
    const from=at;if(kind==='field')take(scope,V+'code');
    take(scope,H+'path '+V+'seed '+H+'fold '+V+'mix '+H+'d '+H+'digest '+V+'answer');
    const pos=scopes.get(keyID)||{H,blocks:0,first:w,last:w,windows:new Set()};
    a.equal(pos.H,H);a.equal(pos.blocks*128,a0);pos.blocks++;pos.last=w;pos.windows.add(w);scopes.set(keyID,pos);
    if(!shift.has(keyID))shift.set(keyID,b.auth?0n:BigInt(0x8100+w));
    roles[H][g===1?'one':'two']++;roles[V].honestRows+=n;
    schedule.push([w,from,at-1,path,keyID,H,V,kind,g,b.at,n,inner,count,anchor,a0,a0+128,pos.first]);
  }
  take('v2/9/w'+w+'/j7','Aseal Bnonce Aopen');
}
for(const x of dem.spaces){
  const name='old/'+x.H+'/field';
  const i=cols.get(name)||0;
  cols.set(name,i+x.n+128);a(cols.get(name)<=ends.get(name));
  take('r6/'+x.id+'/'+x.H+'/'+x.kind,x.H+'image '+other(x.H)+'seed '+x.H+'open');
}
a.equal(p.logical[at].scope,'ports');take('ports','Aports Bports');a.equal(at,31501);
a.equal(ends.size,dem.items.length);
for(const b of dem.items)a.equal(ends.get(b.name),b.count);
for(const [idx,x] of p.ids.entries()){
  a.equal(starts.get(x.id),x.m);
  // Different identities may have the same numerical difference, including zero.
  const k=idx%13===0?0n:(BigInt(idx+3)<<92n)^BigInt(117*idx+1);
  const tags=Buffer.alloc(16*x.m),picked=Buffer.alloc(16*x.m),bits=Buffer.alloc(x.m/8);
  const rows=[];
  for(let j=0;j<x.m;j++){
    const v=BigInt(((j*23+idx*31)^(j>>3)^(idx>>1))&1);
    const t=(BigInt(1+j+19*idx)<<88n)^BigInt(17*j+idx);
    bits[j>>3]|=Number(v)<<(j&7);
    encode([t]).copy(tags,16*j);encode([v?k^t:t]).copy(picked,16*j);
    rows.push({v,t});
  }
  bank.set(x.id,{k,tags,picked,bits,rows});
}
let tagChecks=0,translationChecks=0;
for(const role of ['A','B']){
  const key=require.resolve(base+'registry.cjs');delete require.cache[key];const reg=require(key);
  const tape=p.ids.map(({id,h,m})=>{
    const {k,tags,picked,bits}=bank.get(id),sender=role===h;
    return [id,h,m,sender?k.toString(16):null,sender?null:bits.toString('hex'),(sender?tags:picked).toString('hex')];
  });
  reg.prepare(role,tape,p.blocks);
  for(const [j,b] of p.blocks.entries()){
    const H=role===b.H,V=!H;
    const [, , , , , , , , , , , inner,count,anchor,offset]=schedule[j];
    const t=bank.get(inner),u=bank.get(anchor);
    if(V)a.equal(reg.key(anchor),u.k);
    reg.begin(b);
    if(H)a.equal(reg.inner(),t.k);
    const rows=reg.take({role,phase:1},b.H,count,H?t.k:undefined,cursor);
    const ref=reg.take({role,phase:1},b.V,128,V?u.k:undefined,cursor);
    const raw=rows.take(count,1);rows.exhaust();
    for(let i=0;i<count;i++){
      const z=t.rows[i];a.equal(raw[i].v,H?0n:z.v);
      a.equal(raw[i].t,H?z.t:z.t^z.v*t.k);tagChecks++;
    }
    const actual=ref.take(1,128)[0];ref.exhaust();
    let m=0n,v=0n;
    for(let i=0;i<128;i++){
      const z=u.rows[offset+i],q=1n<<BigInt(i);
      m^=mul(z.t,q);v^=q*z.v;tagChecks++;
    }
    a.equal(actual.v,V?0n:v);a.equal(actual.t,V?m:m^mul(u.k,v));
    if(H){
      const a0=b.kind==='bit'?1n:BigInt(j)+2n,d=b.kind==='bit'?BigInt(j&1):BigInt(33*j);
      const tag=133n,mu=BigInt(41*j+1),f=shift.get(b.keyID);
      // One real project() equation per block, with fixed, shared f.
      const small={...b,n:1,width:b.kind==='bit'?1:16};
      small.len=48+small.width+16;
      const tape=Buffer.alloc(small.len);setRow(tape,small,0,d,mu);
      const h=project(small,[{v:a0,t:tag}],undefined,f,tape)[0];
      const l=project(small,[{v:0n,t:tag^mul(u.k,a0)}],u.k,f,tape)[0];
      a.equal(h.v,a0^d);a.equal(h.t^l.t,mul(u.k^f,h.v));translationChecks++;
    }
  }
  reg.finish();
}
const shared=Object.fromEntries([...scopes].filter(([,s])=>s.blocks>1).map(([id,s])=>[id,{...s,windows:s.windows.size}]));
a.equal(Object.keys(shared).length,6);a.equal(scopes.size,1591);
a.equal(tagChecks,2*538408);a.equal(translationChecks,1971);
a.deepEqual([roles.A.one,roles.A.two,roles.B.one,roles.B.two],[227,9,1730,5]);
const data={hash:report.descriptorHash,windows:p.ws.length,blocks:p.blocks.length,ids:p.ids.length,roles,
  shared,tagChecks,translationChecks,consumedBeforeRestrictions:at-20,portEndExclusive:at,
  pools:dem.spaces,nonalignedROTBlockStarts:{old:byteCuts.old.length,new:byteCuts.new.length},
  note:'Cursor and address checks use complete frozen dimensions. Translation fixtures use one row per block. No network or full tree expansion.'};
const csv=['window,firstSlot,lastSlot,path,keyID,H,V,kind,groups,poolStart,rows,innerID,innerCount,anchorID,startInclusive,endExclusive,firstShiftWindow',...schedule.map(x=>x.join(','))].join('\n')+'\n';
const fs=require('node:fs');
if(process.argv.includes('--record')){
  fs.writeFileSync('windows42.csv',csv,{flag:'wx'});
  fs.writeFileSync('layout42.json',JSON.stringify(data,null,2)+'\n',{flag:'wx'});
}else{
  a.equal(crypto.hash('sha256',fs.readFileSync('windows42.csv')),crypto.hash('sha256',csv));
  a.deepEqual(data,require('./layout42.json'));
}
console.log(JSON.stringify(data));
