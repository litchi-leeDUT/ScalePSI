'use strict';
const assert=require('node:assert/strict');
const {randomBytes,createHash,randomUUID}=require('node:crypto');
const path=require('node:path'),fs=require('node:fs');
const {pair}=require('./run01.cjs');
const {plan:request,offline,network}=require('./offline06.cjs');
const {rot16}=require('./rot06.cjs');
const prev=require('./run05.cjs');
const {price,surcharge}=require('../v36/joint06.cjs');
const {merge}=require('../v36/backend05.cjs');
const {fixture,input}=require('../base/lab/config05.cjs');
const {execute}=require('../base/lab/protocol05.cjs');
const {envelope,verify}=require('../base/lab/verifier08.cjs');
const {mul,vec,decode}=require('../base/lab/field02.cjs');
const roles=['A','B'],n=8;
const hash=x=>createHash('sha256').update(x).digest('hex');
const inputs=overlap=>roles.map(role=>fixture({role,n,overlap,seed:hash('ScalePSI36/synthetic/8/'+overlap)}));
const sum=(xs,f)=>xs.reduce((s,x)=>s+f(x),0);
const context=(id,p)=>hash('ScalePSI36/joint06/'+id+'/'+JSON.stringify(p));
const diagnostics=[{mode:'route',g:2,rg:1},{mode:'block',g:2,rg:1,count:655361}];
function plans(large){
  if(large)return diagnostics;
  return [3,0,3,8,3].flatMap((overlap,i)=>(i%2?['after','before']:['before','after'])
    .map(mode=>({pair:i+1,mode,overlap,g:2,rg:mode==='after'?1:2})))
    .concat({pair:6,mode:'after',overlap:3,g:2,rg:2});
}
function convertFrames(base,isRoute){
  const pre=base.filter(f=>f.phase==='preprocess');
  function resized(f,m){
    const t=f.tag.split('/')[1];
    const len=t==='rot'?m*(f.tag.endsWith('/d')?15:464):
      ['blindA','a','s','t'].includes(t)?32*m:['blindB','b','z'].includes(t)?16*m:f.len;
    return {...f,len};
  }
  if(!isRoute)return pre.filter(f=>!/^new\/product\/(localB|B\/)/.test(f.tag)).map(f=>{
    if(/^new\/product\/d[xy]$/.test(f.tag))return {...f,len:16*n};
    return resized(f,f.tag.startsWith('old/')?128:n);
  });
  const out=pre.slice(0,pre.findIndex(f=>f.tag==='old/pair/localA')).map(f=>resized(f,11));
  const add=(tag,role,len)=>out.push({phase:'preprocess',tag:'old/'+tag,role,len});
  for(let i=0;i<11;i++){
    const tag='route'+i;
    add(tag+'/controls','A',4);
    for(const f of pre.filter(x=>x.tag.startsWith('old/pair/')&&!/^old\/pair\/(localB|B\/)/.test(x.tag))){
      out.push({...f,tag:f.tag.replace('/pair/','/'+tag+'/'),len:/\/(localA|dx|dy|decode)$/.test(f.tag)?16:f.len});
    }
  }
  for(let i=9;i>=0;i--){
    const tag='index'+i;
    add(tag,'A',512);add(tag+'/rho','B',16);add(tag+'/proof','A',32);
  }
  return out.concat(pre.filter(f=>f.tag==='prepared'));
}
function schedule(p){
  const {mode,g,rg}=p,prior=prev.schedule({mode:'after',g});
  if(mode==='before')return prior;
  const base=prior.frames,frames=base.filter(f=>f.phase==='setup');
  const {items,spaces}=mode==='block'?{items:[{name:'old/rot',sender:'A',count:p.count}],spaces:[]}:
    request(mode==='route'?32:n,mode==='route');
  const prices=items.map(x=>price(x,g,rg,frames)),narrow=surcharge(spaces,frames);
  const s=merge(prices);
  frames.push(...base.filter(f=>f.tag==='ports'));
  if(mode!=='block')frames.push(...convertFrames(base,mode==='route'));
  if(mode==='after')frames.push(...base.filter(f=>f.phase==='online'));
  const main=sum(prices.filter(x=>x.name.startsWith('main/')),x=>x.gen.total);
  const bill={main,other:s.gen.total-main,extra:s.check.total+s.refresh.total,
    restricted:narrow.check.total,calls:s.calls.total,sync:64};
  return {frames,bill};
}
async function bucket(p,ctx){
  const data=inputs(p.overlap),run=p.mode==='before'?require('./offline05.cjs').offline:offline;
  const {results,frames,public:rec}=await pair(ctx,io=>execute(io,input(data[roles.indexOf(io.role)],n),
    (...args)=>run(...args,p.g,p.rg)));
  assert.deepEqual(frames,schedule(p).frames);
  const job={context:ctx,kind:'candidate',n,sid:rec.sid,overlap:p.overlap};
  const deliveries={};
  for(const [i,r] of roles.entries()){
    const a=results[i].delivery;
    try{deliveries[r]=envelope(job,r,a);}finally{a.fill(0);}
  }
  const {ns,...verdict}=verify(job,{A:data[0],B:data[1]},deliveries);
  assert(verdict.authenticated&&verdict.correct);
  return {...rec,inputs:data.map(hash),verdict};
}
function expected(p){
  return p.mode==='block'?{checked:p.count}:p.mode==='route'?
    {wires:64,stages:11,switches:352,indices:64,hashes:64,hashTags:192}:
    {correct:true,authenticated:true,values:n,tags:n,shareBytes:544,toChecker:688};
}
async function diagnostic(p,ctx){
  const keys=decode(randomBytes(32),2);
  const ctrl=vec(11,()=>Array.from(randomBytes(32),b=>BigInt(b&1)));
  const {results:[a,b],frames,public:rec}=await pair(ctx,async io=>{
    if(p.mode==='route')return network(io,keys[roles.indexOf(io.role)],io.role==='A'?ctrl:Array(11));
    io.advance('correlation');
    const out=await rot16(io,'old/rot',p.count,p.rg);
    await io.agree('ports');return out;
  });
  assert.deepEqual(frames,schedule(p).frames);
  if(p.mode==='block'){
    assert.deepEqual(Object.keys(a),['first','second']);
    assert.deepEqual(Object.keys(b),['choice','picked']);
    for(const v of [a.first,a.second,b.choice,b.picked])assert.equal(v.length,p.count);
    for(let i=0;i<p.count;i++){
      assert(b.choice[i]<=1);
      assert.equal(b.picked[i],b.choice[i]?a.second[i]:a.first[i]);
    }
  }else{
    const mac=(x,y,k)=>{
      assert.equal(x.t^y.t,mul(k,x.v^y.v),'MAC');
      return x.v^y.v;
    };
    const labels=vec(64,i=>i);
    for(let l=0;l<11;l++){
      const step=1<<Math.min(l,10-l);
      for(let i=0;i<32;i++)if(ctrl[l][i]){
        const j=i+Math.floor(i/step)*step;
        [labels[j],labels[j+step]]=[labels[j+step],labels[j]];
      }
    }
    const k=keys[0]^keys[1];
    for(const [i,j] of labels.entries()){
      assert.equal(b.idx[j].v,0n);
      assert.equal(mac(a.idx[j],b.idx[j],keys[1]),BigInt(i));
      assert.equal(mac(a.output[i],b.output[i],k),mac(a.input[j],b.input[j],k));
    }
    for(const [i,H] of roles.entries())for(let j=0;j<32;j++){
      const word=t=>mac(a.hashes[H][j][t],b.hashes[H][j][t],keys[1-i]);
      const v=word('full');
      assert.equal(word('left'),v&511n);
      assert.equal(word('right'),(v>>9n)&511n);
    }
  }
  return {...rec,verdict:expected(p)};
}
function review(data,large=false){
  assert.match(data.batch,/^[0-9a-f-]{36}$/);
  assert.deepEqual(data.runs.map(x=>x.plan),plans(large));
  const ids=new Set();
  for(const x of data.runs){
    const {plan:p}=x,{frames,bill}=schedule(p);
    assert.equal(x.context,context(data.batch,p));assert.match(x.sid,/^[0-9a-f]{64}$/);
    assert(!ids.has(x.sid));ids.add(x.sid);
    assert.equal(x.layout,hash(JSON.stringify(frames)));
    assert.equal(x.frames,frames.length);
    const phases=[...new Set(frames.map(f=>f.phase))];
    assert.deepEqual(Object.keys(x.counts),phases);assert.deepEqual(x.streams.map(s=>s.phase),phases);
    for(const s of x.streams){
      for(const h of [s.sent,s.received])assert.match(h,/^[0-9a-f]{64}$/);
      const z=frames.filter(f=>f.phase===s.phase),payload=sum(z,f=>f.len);
      const [A,B]=roles.map(r=>sum(z.filter(f=>f.role===r),f=>16+f.tag.length+f.len));
      assert.deepEqual(x.counts[s.phase],{A,B,total:A+B,payload,headers:A+B-payload,frames:z.length});
    }
    assert.equal(x.total,sum(Object.values(x.counts),c=>c.total));
    assert.deepEqual(x.generation,bill);
    assert.equal(x.counts.correlation.payload,sum(Object.values(bill),v=>v));
    if(!large)assert.deepEqual(x.inputs,inputs(p.overlap).map(hash));
    assert.deepEqual(x.verdict,expected(p));
  }
  if(!large)for(let i=0;i<10;i+=2){
    const [x,y]=data.runs.slice(i,i+2);
    assert.deepEqual(x.inputs,y.inputs);
    for(const phase of ['setup','online'])assert.deepEqual(x.counts[phase],y.counts[phase]);
  }
}
async function run(large=false){
  const batch=randomUUID(),runs=[];
  for(const plan of plans(large)){
    const ctx=context(batch,plan);
    const rec=await (large?diagnostic:bucket)(plan,ctx);
    runs.push({plan,context:ctx,...rec,generation:schedule(plan).bill});
  }
  return {batch,node:process.version,openssl:process.versions.openssl,
    scope:'single process, two local projections via MessageChannel, fresh randomness, no LAN',runs};
}
module.exports={run,review,schedule,plans};
if(require.main===module)(async()=>{
  const large=process.argv[2]==='--large',arg=process.argv[large?3:2];
  const file=path.join(__dirname,large?'large06.json':'run06.json');
  assert([undefined,'--record','--check'].includes(arg));
  const data=arg==='--check'?JSON.parse(fs.readFileSync(file,'utf8')):await run(large);
  review(data,large);
  if(arg==='--record')fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n',{flag:'wx'});
  console.log(data.batch,arg==='--check'?'review':'fresh');
  console.table(data.runs.map(({plan:p,frames,total,counts})=>({name:p.mode,size:p.count||(p.mode==='route'?64:n),
    overlap:p.overlap,rg:p.rg,frames,total,...Object.fromEntries(Object.entries(counts).map(([k,v])=>[k,v.total]))})));
})().catch(e=>{console.error(e);process.exitCode=1;});
