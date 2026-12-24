'use strict';
// Single-process serialization counter. Both state projections are inspected
// only by the diagnostics or by the external single-bucket delivery checker.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {randomUUID,randomBytes,createHash}=require('node:crypto');
const {mul,decode,vec}=require('../base/lab/field02.cjs');
const {fixture,input}=require('../base/lab/config05.cjs');
const {execute}=require('../base/lab/protocol05.cjs');
const {verify,envelope}=require('../base/lab/verifier08.cjs');
const {checkRow}=require('../base/lab/orbit10.cjs');
const {pair}=require('./run01.cjs');
const {fixed}=require('./fixed01.cjs');
const {bits,cap}=require('./bits04.cjs');
const {hashPad,hashShift,pack32,decodeMask}=require('./maps04.cjs');
const {price}=require('../v36/bits04.cjs');
const {shape,convert,pool:priorPool}=require('./columns03.cjs');
const {fixtures}=require('./columns02.cjs');
const {offline,orbitPool}=require('./offline04.cjs');
const prev=require('./run03.cjs');
const roles=['A','B'],peer=p=>p==='A'?'B':'A';
const hash=x=>createHash('sha256').update(x).digest('hex');
const word=()=>decode(randomBytes(16),1)[0];
const sum=(xs,f=x=>x)=>xs.reduce((a,x)=>a+f(x),0);
const D=229,caps=[1,2],n=8;
const inputs=o=>roles.map(role=>fixture({role,n,overlap:o,seed:hash('ScalePSI36/synthetic/8/'+o)}));
const ctx=(id,name)=>hash('ScalePSI36/round04/'+id+'/'+name);
const plans=[
  {name:'row-fixed',kind:'row',g:0},
  {name:'row-2',kind:'row',g:2},
  {name:'row-2-split',kind:'row',g:2,limit:8192},
  {name:'row-3',kind:'row',g:3},
  {name:'maps',kind:'maps',g:2,limit:191},
  {name:'orbit3',kind:'table',g:3},
  {name:'before',kind:'bucket',g:2,overlap:3},
  {name:'flat2',kind:'bucket',g:2,overlap:3},
  {name:'flat3',kind:'bucket',g:3,overlap:3},
  {name:'flat2-zero',kind:'bucket',g:2,overlap:0},
  {name:'flat2-all',kind:'bucket',g:2,overlap:8}
];
const largePlans=[{name:'cap-3',kind:'cap',g:3}];
const columnPlans=['orbit3-before','orbit3-after'].map(name=>({name,kind:'table',g:3,sizes:[65,64]}));
function scenarios(large){
  return large==='columns'?columnPlans:large?largePlans:plans;
}
function pools({kind,g,sizes=caps}){
  if(kind==='cap')return [['new','B',cap]];
  if(kind==='row')return g?[['orbit','A',14720]]:[];
  if(kind==='maps')return [['old','A',257],['old','B',257],['new','B',129]];
  if(kind==='table')return [['orbit','A',sum(sizes)*57*128]];
  return roles.map(H=>['old',H,10760]);
}
function layout(plan){
  const {kind,g,name,limit=cap}=plan;
  const base=prev.layout(kind==='table'?'orbit3':'flat'+g,kind==='table'?(plan.sizes??caps):[n]);
  if(name==='before'||name==='orbit3-before')return base;
  const out=base.filter(r=>r.phase==='setup');
  const add=(tag,role,len)=>out.push({phase:'correlation',tag,role,len});
  function extension(prefix,p,count,rot=false){
    const t=rot?'ext/A/':prefix+'fixed/'+p+'/0/',b=rot?'base/A/':t;
    add(b+'S',peer(p),4224);add(b+'R',p,4224);
    for(let j=0;j<4;j++)add(t+'U'+j,peer(p),32*(16+Math.ceil(count/8)));
    add(t+'challenge',p,32);add(t+'proof',peer(p),32);
    for(const r of roles)add(t+'accepted',r,32);
  }
  const phase=base.filter(r=>r.phase==='correlation');
  const packed=phase.filter(x=>/^(v2\/)?p3\//.test(x.tag));
  if(kind==='table')out.push(...packed);
  if(kind==='bucket'){
    extension('','A',107136,true);
    extension('v2/tree4/0/','A',1984);
  }
  if(kind==='row'&&!g)extension('','B',14720);
  for(const [id,H,count] of pools(plan))for(let j=0;j*limit<count;j++){
    const V=peer(H),t='b4/'+id+'/'+H+'/'+g+'/'+j+'/',T=16*g;
    extension('v2/'+t+'tree/',H,8*T);
    extension('v2/'+t+'anchor/',V,128);
    const len=Math.min(limit,count-j*limit);
    add(t+'path',H,T*112+(T-1)*(Math.ceil(len/8)+40));
    add(t+'seed',V,32);add(t+'fold',H,24*(1+8*T));
    add(t+'mix',V,g*16);add(t+'d',H,16);add(t+'digest',H,32);add(t+'answer',V,16);
  }
  if(kind==='bucket'){
    extension('v2/small4/new/','B',1024);extension('v2/small4/new/','A',8);
    out.push(...phase.filter(x=>/^v2\/(old|new)\/(alpha|beta|direct)\//.test(x.tag)),...packed);
  }
  for(const r of roles)add('ports',r,32);
  if(['bucket','table'].includes(kind))out.push(...base.filter(x=>!['setup','correlation'].includes(x.phase)));
  return out;
}
function bill(plan){
  const {g,kind,limit}=plan;
  if(plan.name==='before')return prev.bill('flat2',[n]);
  const prices=pools(plan).map(([,H,x])=>price(x,H,g,limit));
  const gen=sum(prices,p=>p.gen.total),checks=sum(prices,p=>p.adjust.total);
  const fee=sum(prices,p=>p.calls.total);
  if(kind==='bucket'){
    const x=prev.bill('flat'+g,[n]);
    // Remove the two old pools, tree0 and new output pads. 2 ROT and
    // 2 old extensions become one ROT, 1 tree, 2 output and 4 bit calls.
    return {...x,other:x.other-21520*16-(1984+1032)*16+gen,extra:x.extra+checks,
      calls:x.calls+fee};
  }
  if(kind==='table'){
    const sizes=plan.sizes??caps,x=prev.bill('orbit3',sizes);
    if(plan.name==='orbit3-before')return x;
    const count=128*57*sum(sizes);
    return {...x,main:x.main-16*count+gen,extra:x.extra+checks,
      calls:x.calls-10624*Math.ceil(count/899968)+fee};
  }
  const row=kind==='row';
  return {main:row?(g?gen:14720*16):0,other:row?0:gen,extra:checks,calls:g?fee:10624,sync:64};
}
function checkLines(a,b,k){
  assert.equal(a.length,b.length);
  for(const [i,w] of a.entries()){
    assert(w.v===0n||w.v===1n);assert.equal(b[i].v,0n);
    assert.equal(w.t^b[i].t,k*w.v,'bit tag');
  }
}
function maps(results,keys){
  const code=pack32(),masks=[];
  for(let j=0;j<2;j++){
    const k=keys[j],a=results[j][j],b=results[1-j][j];
    const H=hashPad(a.slice(0,128)),V=hashPad(b.slice(0,128));
    const x=word(),d=x^H[0].v;
    const u=hashShift(H,d),v=hashShift(V,d,k);
    assert.deepEqual(u.map(z=>z.v),[x,x&511n,512n+((x>>9n)&511n)]);
    for(let i=0;i<3;i++){
      assert.equal(H[i].t^V[i].t,mul(k,H[i].v));
      assert.equal(u[i].t^v[i].t,mul(k,u[i].v));
    }
    const p=decodeMask(a.slice(128,256),code),q=decodeMask(b.slice(128,256),code);
    const r=p.bits.reduceRight((y,w)=>2n*y+w.v,0n);
    assert.equal(code.decode(p.whole.v),r);assert.equal(code.decode(p.kernel.v),0n);
    for(const key of ['kernel','whole'])assert.equal(p[key].t^q[key].t,mul(k,p[key].v));
    masks.push(p);
  }
  const x=word()&0xffffffffn,y=word()&0xffffffffn;
  const d=code.decode(mul(code.encode(x),code.encode(y))^masks[0].whole.v^masks[1].whole.v);
  for(let i=0;i<32;i++){
    const z=masks[0].bits[i].v^masks[1].bits[i].v^((d>>BigInt(i))&1n);
    assert.equal(z,((x&y)>>BigInt(i))&1n);
  }
  return {bits:643,hashes:2,candidates:4,decoded:32,kernel:192,span:code.rank};
}
async function diagnostic(plan,context,root){
  const specs=pools(plan),keys=vec(Math.max(1,specs.length),word);
  const {results,frames,public:rec}=await pair(context,async io=>{
    io.advance('correlation');
    const out=[];
    if(!plan.g){
      const p=await fixed(io,'B',14720,io.role==='B'?keys[0]:undefined);
      out.push(p.take(14720,1));p.exhaust();
    }
    for(const [i,[id,H,m]] of specs.entries()){
      const p=await bits(io,id,H,io.role===H?undefined:keys[i],m,plan.g,plan.limit);
      out.push(p.take(m));p.exhaust();
    }
    await io.agree('ports');return out;
  });
  assert.deepEqual(frames,layout(plan));
  for(const [j,[,H]] of specs.entries()){
    const i=roles.indexOf(H);checkLines(results[i][j],results[1-i][j],keys[j]);
  }
  const verdict=plan.kind==='row'?checkRow(D,root,keys[0],results[0][0],results[1][0]):
    plan.kind==='cap'?{bits:cap}:maps(results,keys);
  return {...rec,verdict};
}
async function table(plan,context,root,common){
  const sizes=plan.sizes??caps,p=shape(sizes,D,'orbit',plan.g),raw=common??fixtures(p),k=roles.map(word);
  const getPool=plan.name==='orbit3-before'?priorPool:orbitPool;
  const {results:[a,b],frames,public:rec}=await pair(context,async io=>{
    io.advance('correlation');
    const key=k[roles.indexOf(io.role)],pool=await getPool(io,key,p);
    await io.agree('ports');io.advance('preprocess');
    return convert(io,key,raw.map(r=>r[io.role]),p,pool);
  });
  assert.deepEqual(frames,layout(plan));
  const shared=(l,r)=>{
    const v=l.v^r.v;
    assert.equal(l.t^r.t,mul(k[0]^k[1],v));return v;
  };
  for(const [i,c] of sizes.entries()){
    const l=a[i],r=b[i];
    assert.deepEqual(l.off,r.off);
    for(const key of ['R','x'])for(const [j,w] of l[key].entries())
      assert.equal(w.t^r[key][j].t,mul(k[1],w.v));
    const columns=l.B.map((w,j)=>shared(w,r.B[j]));
    for(let row=0;row<c;row++){
      let value=1n;
      for(let j=0;j<D;j++){
        value=mul(value,l.p[row*D].v);
        const at=row*D+j;
        assert.equal(shared(l.p[at],r.p[at]),value);
        assert.equal(shared(l.prod[at],r.prod[at]),mul(columns[j],value));
      }
    }
  }
  return {...rec,verdict:{caps:sizes,D,locks:p.L,products:p.N*D,orbitBits:p.count.bits}};
}
async function bucket(plan,context){
  const data=inputs(plan.overlap);
  const use=plan.name==='before'?require('./offline03.cjs').offline:offline;
  const {results,frames,public:rec}=await pair(context,io=>execute(io,input(data[roles.indexOf(io.role)],n),
    (...args)=>use(...args,plan.g)));
  assert.deepEqual(frames,layout(plan));
  const job={kind:'candidate',context,sid:rec.sid,n,overlap:plan.overlap};
  const deliveries=Object.fromEntries(roles.map((r,i)=>{
    const x=results[i].delivery;
    try{return [r,envelope(job,r,x)];}finally{x.fill(0);}
  }));
  const {ns,...verdict}=verify(job,{A:data[0],B:data[1]},deliveries);
  assert(verdict.correct&&verdict.authenticated);
  return {...rec,inputs:data.map(hash),verdict};
}
function review(data,large=false){
  assert.match(data.batch,/^[0-9a-f-]{36}$/);
  assert.deepEqual(data.runs.map(x=>x.plan),scenarios(large));
  const ids=new Set();
  for(const x of data.runs){
    const {plan:p}=x,rows=layout(p);
    assert.match(x.sid,/^[a-f0-9]{64}$/);assert(!ids.has(x.sid));ids.add(x.sid);
    assert.equal(x.context,ctx(data.batch,p.name));
    assert.equal(x.layout,hash(JSON.stringify(rows)));
    assert.equal(x.frames,rows.length);assert.equal(x.total,sum(rows,r=>16+r.tag.length+r.len));
    const phases=[...new Set(rows.map(x=>x.phase))];
    assert.deepEqual(x.streams.map(s=>s.phase),phases);assert.deepEqual(Object.keys(x.counts),phases);
    for(const s of x.streams){
      for(const d of [s.sent,s.received])assert.match(d,/^[a-f0-9]{64}$/);
      const v=rows.filter(r=>r.phase===s.phase),payload=sum(v,r=>r.len);
      const [A,B]=roles.map(p=>sum(v.filter(r=>r.role===p),r=>r.len+16+r.tag.length));
      assert.deepEqual(x.counts[s.phase],{A,B,total:A+B,headers:A+B-payload,frames:v.length,payload});
    }
    assert.deepEqual(x.generation,bill(p));assert.equal(sum(Object.values(x.generation)),x.counts.correlation.payload);
    if(p.kind==='bucket')assert.deepEqual(x.inputs,inputs(p.overlap).map(hash));
    assert.deepEqual(x.verdict,{
      bucket:{correct:true,authenticated:true,values:8,tags:8,shareBytes:544,toChecker:688},
      row:{degrees:229,representatives:115,coordinates:14720,offsetBytes:1840},
      table:p.sizes?{caps:[65,64],D,locks:29999,products:29541,orbitBits:941184}:
        {caps,D,locks:1145,products:687,orbitBits:21888},cap:{bits:655360},
      maps:{bits:643,hashes:2,candidates:4,decoded:32,kernel:192,span:107}
    }[p.kind]);
  }
}
async function run(large=false){
  const batch=randomUUID(),runs=[],root=word()||1n;
  const common=large==='columns'?fixtures({caps:[65,64],D}):undefined;
  for(const plan of scenarios(large)){
    const context=ctx(batch,plan.name);
    const fn=plan.kind==='bucket'?bucket:plan.kind==='table'?table:diagnostic;
    const record=await fn(plan,context,root,common);
    runs.push({plan,context,...record,generation:bill(plan)});
  }
  return {scope:'local serialization, independent keys and sessions, no private tapes or physical LAN',batch,runs};
}
module.exports={plans,layout,bill,review,run};
if(require.main===module)(async()=>{
  const large=process.argv[2]==='--columns'?'columns':process.argv[2]==='--large',arg=process.argv[large?3:2];
  const file=path.join(__dirname,large==='columns'?'columns04.json':large?'large04.json':'run04.json');
  assert([undefined,'--record','--check'].includes(arg));
  const data=arg==='--check'?JSON.parse(fs.readFileSync(file,'utf8')):await run(large);
  review(data,large);
  if(arg==='--record')fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n',{flag:'wx'});
  console.log(data.batch,arg==='--check'?'review':'fresh');
  console.table(data.runs.map(({plan,frames,total,counts})=>({name:plan.name,frames,total,
    ...Object.fromEntries(Object.entries(counts).map(([k,v])=>[k,v.total]))})));
})().catch(e=>{console.error(e);process.exitCode=1;});
