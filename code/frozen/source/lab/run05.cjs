'use strict';
const assert=require('node:assert/strict');
const {randomBytes,createHash,randomUUID}=require('node:crypto');
const path=require('node:path'),fs=require('node:fs');
const {pair}=require('./run01.cjs');
const {session}=require('./backend05.cjs');
const {requests,offline}=require('./offline05.cjs');
const prev=require('./run04.cjs');
const {quote,merge}=require('../v36/backend05.cjs');
const {fixture,input}=require('../base/lab/config05.cjs');
const {execute}=require('../base/lab/protocol05.cjs');
const {envelope,verify}=require('../base/lab/verifier08.cjs');
const {mul,Q,decode}=require('../base/lab/field02.cjs');
const roles=['A','B'],n=8;
const hash=x=>createHash('sha256').update(x).digest('hex');
const inputs=overlap=>roles.map(role=>fixture({role,n,overlap,seed:hash('ScalePSI36/synthetic/8/'+overlap)}));
const sum=(xs,f)=>xs.reduce((s,x)=>s+f(x),0);
const context=(id,p)=>hash('ScalePSI36/backend05/'+id+'/'+JSON.stringify(p));
const diagnostics=[
  {name:'old/beta',sender:'B',count:50001,g:2},
  {name:'tree1023',sender:'A',count:248*229,g:2},
  {name:'old/rot',sender:'A',count:655361,g:2},
  {name:'main/B',sender:'A',count:50000,g:3}
];
function plans(large){
  if(large)return diagnostics;
  return [3,0,3,8,3].flatMap((overlap,i)=>(i%2?['after','before']:['before','after'])
    .map(mode=>({pair:i+1,mode,overlap,g:2}))).concat({pair:6,mode:'after',overlap:3,g:3});
}
function schedule(plan){
  const {mode,g}=plan,old={kind:'bucket',name:'flat'+g,g};
  const base=prev.layout(old);
  if(mode==='before')return {frames:base,bill:prev.bill(old)};
  const frames=base.filter(f=>f.phase==='setup');
  const req=mode?requests(n):[plan];
  const prices=req.map(x=>quote(x,g,{},frames)),s=merge(prices);
  frames.push(...base.filter(f=>f.tag==='ports'||(mode&&['preprocess','online'].includes(f.phase))));
  const main=sum(prices.filter(x=>x.name.startsWith('main/')),x=>x.gen.total);
  const bill={main,other:s.gen.total-main,extra:s.check.total+s.refresh.total,calls:s.calls.total,sync:64};
  return {frames,bill};
}
async function bucket(p,ctx){
  const data=inputs(p.overlap),run=p.mode==='before'?require('./offline04.cjs').offline:offline;
  const {results,frames,public:rec}=await pair(ctx,io=>execute(io,input(data[roles.indexOf(io.role)],n),
    (...args)=>run(...args,p.g)));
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
// Outside the protocol. Inspect both projections on synthetic random data.
function validate(p,V,H,k){
  const {count,name}=p;
  if(name.endsWith('/rot')){
    assert.deepEqual(Object.keys(V).sort(),['first','second']);
    assert.deepEqual(Object.keys(H).sort(),['choice','picked']);
    for(const z of [V.first,V.second,H.picked,H.choice])assert.equal(z.length,count);
    for(let i=0;i<count;i++){
      const b=H.choice[i];
      assert((b===0||b===1)&&0n<=V.first[i]&&V.first[i]<4n&&0n<=V.second[i]&&V.second[i]<4n);
      assert.equal(H.picked[i],b?V.second[i]:V.first[i]);
    }
  }else{
    assert(!Object.hasOwn(H,'delta'));
    if(name.startsWith('tree')||/\/(alpha|beta)$/.test(name)){
      k=V.delta;assert(typeof k==='bigint'&&0n<=k&&k<Q);
    }else assert(!Object.hasOwn(V,'delta'));
    assert.equal(V.rows.length,count);assert.equal(H.rows.length,count);
    for(const [i,{v,t}] of H.rows.entries()){
      if(name.startsWith('tree')||name.endsWith('/bit'))assert(v===0n||v===1n);
      assert.equal(V.rows[i].v,0n);assert.equal(V.rows[i].t,t^mul(k,v));
    }
  }
  return {checked:count};
}
async function diagnostic(p,ctx){
  const [A,B]=decode(randomBytes(32),2);
  const {results,frames,public:rec}=await pair(ctx,async io=>{
    io.advance('correlation');
    const take=session(io,io.role==='A'?A:B,0n,{g:p.g});
    const b=await take(p.name,p.count);await io.agree('ports');return b;
  });
  assert.deepEqual(frames,schedule(p).frames);
  const v=roles.indexOf(p.sender);
  return {...rec,verdict:validate(p,results[v],results[1-v],v?B:A)};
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
    if(p.mode){
      assert.deepEqual(x.inputs,inputs(p.overlap).map(hash));
      assert.deepEqual(x.verdict,{correct:true,authenticated:true,values:n,tags:n,shareBytes:544,toChecker:688});
    }else assert.deepEqual(x.verdict,{checked:p.count});
  }
  if(!large)for(let i=0;i<10;i+=2){
    const [x,y]=data.runs.slice(i,i+2);
    assert.deepEqual(x.inputs,y.inputs);
    for(const phase of ['setup','preprocess','online'])assert.deepEqual(x.counts[phase],y.counts[phase]);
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
module.exports={run,review,schedule,validate,plans};
if(require.main===module)(async()=>{
  const large=process.argv[2]==='--large',arg=process.argv[large?3:2];
  const file=path.join(__dirname,large?'large05.json':'run05.json');
  assert([undefined,'--record','--check'].includes(arg));
  const data=arg==='--check'?JSON.parse(fs.readFileSync(file,'utf8')):await run(large);
  review(data,large);
  if(arg==='--record')fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n',{flag:'wx'});
  console.log(data.batch,arg==='--check'?'review':'fresh');
  console.table(data.runs.map(({plan:p,frames,total,counts})=>({name:p.name||p.mode,n:p.count||n,
    overlap:p.overlap,g:p.g,frames,total,...Object.fromEntries(Object.entries(counts).map(([k,v])=>[k,v.total]))})));
})().catch(e=>{console.error(e);process.exitCode=1;});
