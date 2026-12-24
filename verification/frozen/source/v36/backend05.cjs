'use strict';
// Full-mode counterfactual. Independently expand the actual adapter wire
// format and reconcile every generator byte with the old per-tree formulas.
const assert=require('node:assert/strict');
const path=require('node:path'),fs=require('node:fs');
const prior=require('./bits04.cjs'),batch=require('./batch03.cjs');
const {header}=require('../base/lab/channel05.cjs');
const roles=['A','B'],peer=x=>x==='A'?'B':'A';
const amt=(A=0,B=0)=>({A,B,total:A+B});
const sum=(a,f=x=>x)=>a.reduce((r,x)=>r+f(x),0);
const plus=(...xs)=>amt(...roles.map(p=>sum(xs,x=>x[p])));
const add=(x,p,m)=>{x[p]+=m;x.total+=m;};
function block(name,j,n,V,binary,g){
  const H=peer(V),base='v2/5/'+name+'/'+j+'/',pre=(binary?'b4/old/':'p3/')+H+'/'+g+'/0/';
  const out=[],gen=amt(),check=amt(),calls=amt(),refresh=amt(),headers=amt();
  const line=(tag,role,len,dst=check)=>{
    const t=base+tag;
    add(headers,role,header(1,role,out.length,t,len).length);
    add(dst,role,len);
    out.push({phase:'correlation',tag:t,role,len});
  };
  for(const [type,p,k] of [['tree',H,(binary?128:248)*g],['anchor',V,128]]){
    const q=peer(p),stem='v2/'+pre+type+'/fixed/'+p+'/0/';
    line(stem+'S',q,4224,calls);line(stem+'R',p,4224,calls);
    for(let t=0;t<4;t++)line(stem+'U'+t,q,32*(16+k/8),calls);
    add(calls,q,-16*k);add(gen,q,16*k);
    line(stem+'challenge',p,32,calls);line(stem+'proof',q,32,calls);
    for(const r of roles)line(stem+'accepted',r,32,calls);
  }
  const t=(binary?16:31)*g;
  if(!binary)line(pre+'code',V,1935*g);
  const len=112*t+(binary?(t-1)*(Math.ceil(n/8)+40):(t-16)*(n+65));
  line(pre+'path',H,len);
  const paths=112*t+(binary?0:15*g*n);
  add(check,H,-paths);add(gen,H,paths);
  line(pre+'seed',V,32);
  line(pre+'fold',H,binary?24*(1+8*t):64*(16+t));
  line(pre+'mix',V,16*g);line(pre+'d',H,16);
  line(pre+'digest',H,32);line(pre+'answer',V,16);
  line('seal',V,32,refresh);line('nonce',H,32,refresh);line('open',V,32,refresh);
  assert.deepEqual(calls,amt(10624,10624));
  const payload=plus(gen,check,calls,refresh);
  for(const r of roles)assert.equal(payload[r],sum(out.filter(x=>x.role===r),x=>x.len));
  return {gen,check,calls,refresh,headers,payload,out};
}
function quote({name,count,sender},g,opt={},frames){
  const binary=/^(tree\d+|(old|new)\/(rot|[AB]\/bit))$/.test(name),H=peer(sender);
  const cap=binary?(opt.binary??655360):(opt.field??50000);
  assert(roles.includes(sender)&&[2,3].includes(g)&&Number.isSafeInteger(count)&&count>0);
  assert(Number.isSafeInteger(cap)&&cap>0&&cap<=(binary?655360:50000));
  const b=Math.ceil(count/cap);
  const a={name,H,count,binary,b,frames:0,gen:amt(),check:amt(),calls:amt(),refresh:amt(),headers:amt(),payload:amt()};
  for(let j=0;j<b;j++){
    const item=block(name,j,Math.min(count-cap*j,cap),sender,binary,g);
    for(const k of ['gen','check','calls','refresh','headers','payload'])a[k]=plus(a[k],item[k]);
    a.frames+=item.out.length;
    if(frames)frames.push(...item.out);
  }
  if(binary){
    const r=prior.price(count,H,g,cap);
    assert.deepEqual([a.gen,a.check,a.calls],[r.gen,r.adjust,r.calls]);
  }else{
    const p=batch.charge({A:count,B:count},g,cap).parts[H];
    assert.equal(a.gen[H],p.anchor+p.tree+p.rs);
    assert.equal(a.gen[sender],p.cot);
    assert.equal(a.check[H],p.align+p.sacrifice+p.response+48*b);
    assert.equal(a.check[sender],p.syndrome+p.seed+p.mix+16*b);
  }
  assert.equal(a.refresh.total,96*b);
  return a;
}
function merge(items){
  const d={b:sum(items,x=>x.b),frames:sum(items,x=>x.frames)};
  for(const k of ['gen','check','calls','refresh','headers','payload'])d[k]=plus(...items.map(x=>x[k]));
  d.wire=plus(d.payload,d.headers);
  return d;
}
function errors(g,fields,bits,rot){
  const den=1n<<512n,G=1n<<40n;
  const prev=batch.build().cases.find(x=>x.name==='flat'+g).added;
  const a=Object.values(prev.perBlock).reduce((s,x)=>s+BigInt(x),0n)*BigInt(fields);
  const b=BigInt(prior.bound(g,bits).numerator)<<128n;
  // Separate per-block RO comparison including late/missing openings,
  // programming before reveal, and early branch/seed queries. No OT reduction.
  const c=BigInt(fields+bits)*8n*(G+2n)**2n*(den>>256n);
  const d=BigInt(rot)*G*(den>>128n);
  const num=a+b+c+d;
  return {G:Number(G),denPower:512,fields,bits,rot,fieldNum:String(a),bitNum:String(b),
    refreshNum:String(c),branchNum:String(d),upperTimes1e32:String((num*10n**32n+den-1n)/den)};
}
function build(){
  const old=prior.build(),{n,K,D,P}=old.shape,pools=require('./field02.cjs').build().list;
  const r=old.cases.find(x=>x.g===2&&x.mode==='flat'&&x.limit===655360);
  const req=[];
  for(const H of roles)req.push({name:'main/'+H,sender:peer(H),count:r.count[H]});
  for(const p of pools)req.push({name:p.domain+'/'+(p.long?p.scalar:p.H+'/field'),sender:p.V,count:p.other});
  for(const id of ['old','new']){
    for(const H of roles)req.push({name:id+'/'+H+'/bit',sender:peer(H),count:(id==='old'?old.old:old.output)[H]});
    req.push({name:id+'/rot',sender:'A',count:1488*(id==='old'?P:n)});
  }
  assert.equal(new Set(req.map(x=>x.name)).size,16);
  const tree=i=>({name:'tree'+i,sender:'A',count:248*D});
  function row(g,opt={}){
    const quotes=req.map(x=>quote(x,g,opt)),trees=Array.from({length:K},(_,i)=>quote(tree(i),g,opt));
    const table=merge(quotes.slice(0,2)),fields=merge(quotes.slice(2,10));
    const rot=quotes.filter(x=>x.name.endsWith('/rot')),bits=quotes.filter(x=>x.name.endsWith('/bit'));
    const groups={table,fields,bits:merge(bits),rot:merge(rot),trees:merge(trees)};
    assert.equal(sum(rot,x=>x.count),old.nr);assert.equal(sum(trees,x=>x.count),old.nc);
    assert.equal(sum(quotes.slice(2,10),x=>x.count)*2048,old.fields.total);
    assert.equal(sum(bits,x=>x.count),r.units);
    const other=plus(fields.gen,groups.bits.gen,groups.rot.gen,groups.trees.gen);
    const all=merge(Object.values(groups)),main=table.gen,adjust=plus(all.check,all.refresh);
    const {conversion,online,reserve}=r;
    const body=plus(main,other,adjust,conversion,online),cold=body.total+reserve;
    const withCalls=cold+all.calls.total;
    // Setup + ports barrier + all generator headers for this specific format.
    // Do not assign a zero price to conversion framing or channel security.
    const sync=2*(32+16+'ports'.length),setup=276;
    const framed=withCalls+all.headers.total+sync+setup;
    assert.equal(framed,all.wire.total+sync+setup+conversion.total+online.total+reserve);
    const cf=table.b+fields.b,cb=all.b-cf;
    const baseline=old.cases.find(x=>x.mode==='flat'&&x.g===g&&x.limit===655360);
    if(!opt.field&&!opt.binary){
      assert.deepEqual(table.gen,baseline.main);
      assert.deepEqual(plus(table.check,groups.bits.check),baseline.adjust);
      assert.deepEqual(plus(groups.bits.gen,old.fields,old.rot,old.tree),baseline.other);
      assert.equal(cold,baseline.cold-old.kept.total+fields.gen.total+fields.check.total+
        groups.rot.gen.total+groups.rot.check.total+groups.trees.gen.total+groups.trees.check.total+all.refresh.total);
    }
    return {g,fieldCap:opt.field??50000,bitCap:opt.binary??655360,groups,main,other,adjust,
      checks:all.check,refresh:all.refresh,conversion,online,reserve,body,cold,saved04:r.cold-cold,
      saved35:old.v35-cold,overTarget:cold-old.target,calls:all.calls,extensions:all.b*2,withCalls,
      savedCalls04:r.withCalls-withCalls,setup,sync,generationHeaders:all.headers,framed,
      local:errors(g,cf,cb,groups.rot.b)};
  }
  const cases=[row(2),row(3),row(2,{field:7031,binary:65536})];
  return {scope:'conditional full layout only, B sent once, no primary run',shape:old.shape,
    v35:old.v35,target:old.target,previous:{main:r.main,other:r.other,adjust:r.adjust,conversion:r.conversion,
      online:r.online,reserve:r.reserve,cold:r.cold,withCalls:r.withCalls,fields:old.fields,rot:old.rot,tree:old.tree},
    requests:req,tree:{...tree(0),buckets:K},cases,unknown:[
      'actual joint security, extra checks, malicious base OT and designated scalars',
      'transport authentication, deployment setup, full conversion framing and online excess',
      'native library price, primary runtime and peak memory']};
}
module.exports={build,quote,merge,errors,block};
if(require.main===module){
  const data=build(),file=path.join(__dirname,'budget05.json'),arg=process.argv[2];
  assert([undefined,'--write','--check'].includes(arg));
  if(arg==='--write')fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n');
  if(arg==='--check')assert.deepEqual(JSON.parse(fs.readFileSync(file,'utf8')),data);
  console.table(data.cases.map(x=>({g:x.g,field:x.fieldCap,bit:x.bitCap,main:x.main.total,other:x.other.total,
    adjust:x.adjust.total,cold:x.cold,withCalls:x.withCalls,framed:x.framed,local1e32:x.local.upperTimes1e32})));
}
