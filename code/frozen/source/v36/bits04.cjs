'use strict';
// Full layout conditional sender payloads. Rebuild pools from typed consumers,
// not by multiplying the reduction of one row by the whole table.
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const prior=require('./batch03.cjs');
const roles=['A','B'],peer=p=>p==='A'?'B':'A';
const amount=(A=0,B=0)=>({A,B,total:A+B});
const sum=(xs,f=x=>x)=>xs.reduce((a,x)=>a+f(x),0);
const combine=(...xs)=>amount(...roles.map(p=>sum(xs,x=>x[p])));
const add=(v,p,n)=>{v[p]+=n;v.total+=n;};
function price(n,H,g,limit=655360){
  assert(roles.includes(H)&&[2,3].includes(g)&&Number.isSafeInteger(n)&&n>0&&
    Number.isSafeInteger(limit)&&limit>0&&limit<=655360);
  const V=peer(H),b=Math.ceil(n/limit),T=16*g;
  const bytes=(b-1)*Math.ceil(limit/8)+Math.ceil((n-(b-1)*limit)/8);
  const gen=amount(),adjust=amount(),calls=amount(10624*b,10624*b);
  const parts={cot:128*T*b,anchor:2048*b,paths:112*T*b,
    align:(T-1)*bytes,trial:(T-1)*16*b,tail:(T-1)*24*b,seed:32*b,
    fold:24*(1+8*T)*b,mix:16*g*b,match:64*b};
  add(gen,V,parts.cot);add(gen,H,parts.anchor+parts.paths);
  add(adjust,H,parts.align+parts.trial+parts.tail+parts.fold+48*b);
  add(adjust,V,parts.seed+parts.mix+16*b);
  const payload=combine(gen,adjust),maxPath=112*T+(T-1)*(Math.ceil(Math.min(n,limit)/8)+40);
  assert(maxPath<=4194304&&payload.total===sum(Object.values(parts)));
  return {H,V,n,g,limit,b,padBits:8*bytes-n,parts,gen,adjust,calls,maxPath,payload,
    withCalls:payload.total+calls.total};
}
function bound(g,b){
  const G=1n<<40n,scale=1n<<384n,q=1n<<128n;
  const candidates=BigInt(1+128*g*32640);
  const terms={fold:candidates**2n*(scale>>192n),singleton:scale/q**BigInt(g),
    filter:scale>>BigInt(1+64*(g-1)),hiddenAndMatch:(3n*G+4n)*(scale>>128n),
    seedAndGuess:(4n*G+4n)*(scale>>256n)};
  assert(terms.fold*(1n<<144n)<scale);
  const num=BigInt(b)*Object.values(terms).reduce((x,y)=>x+y);
  return {G:Number(G),denPower:384,perBatch:Object.fromEntries(Object.entries(terms).map(([k,v])=>[k,String(v)])),
    numerator:String(num),upperTimes1e32:String((num*10n**32n+scale-1n)/scale)};
}
function build(){
  const r=prior.build(),{rows,summary:s}=require('./ledger.cjs').build();
  const {n,N,K,D,bits,L,C}=r.shape,{P}=s.shape;
  const flat=r.cases.find(x=>x.name==='flat2'),orbit=r.cases.find(x=>x.name==='orbit3');
  const source=rows.filter(x=>x.kind==='NB'&&x.group!=='main');
  const groups={};
  for(const x of source){
    assert(x.sender===peer(x.holder)&&x.delta==='fixed '+(x.domain==='old'?'k':'omega')+x.sender);
    const use=x.domain+'/'+x.group+(x.group==='decode'?'/'+x.use:'');
    add(groups[use]??=amount(),x.holder,x.count);
  }
  assert.deepEqual(groups,{
    'old/copy':amount(n,n),'new/copy':amount(n,n),'old/route':amount(33*n),
    'old/decode/decoded':amount(32*P,32*P),'old/decode/kernel':amount(96*P,96*P),
    'old/gates':amount(193*N,193*N),'old/input':amount(127*n,127*n),
    'old/hash':amount(128*N,128*n),'old/flag':amount(N)
  });
  const old=combine(...Object.entries(groups).filter(([id])=>id.startsWith('old/')).map(([,x])=>x));
  const output=groups['new/copy'],nc=248*C,nr=744*2*(P+n);
  assert.deepEqual([old.total+output.total+bits,nc,nr],[s.units.NB,s.units.NC,s.units.NR]);
  const fields=amount(),fieldCalls=amount();
  for(const x of require('./field02.cjs').build().list){
    add(fields,x.H,2048*x.other);
    const b=Math.ceil(x.other/7031);
    add(fieldCalls,x.V,4288*b);add(fieldCalls,x.H,6336*b);
  }
  const rot=amount(0,16*nr),tree=amount(0,16*nc);
  const before=combine(fields,rot,tree,amount(16*nc),
    amount(16*old.A,16*old.B),amount(32*output.A,32*output.B));
  assert.deepEqual(before,flat.other);
  const bRot=Math.ceil(nr/900000);
  const fixedCalls=combine(fieldCalls,amount((bRot+K)*4288,(bRot+K)*6336));
  const kept=combine(fields,rot,tree);
  const direct=combine(kept,amount(16*(old.A+n),16*(old.B+n)));
  assert.equal(before.total-direct.total,16*(nc+output.total));
  const directCalls=combine(fixedCalls,flat.packed.calls);
  for(const H of roles)for(const count of [old[H],output[H]]){
    const b=Math.ceil(count/900000);
    add(directCalls,H,6336*b);add(directCalls,peer(H),4288*b);
  }
  const directCold=flat.cold-before.total+direct.total;
  function scenario(mode,g,limit){
    const useOrbit=mode==='orbit',base=useOrbit?orbit:flat;
    const count=useOrbit?amount(C+58*N+L+N+K,C+1+L):amount(2*L+N+K,C+1+L);
    assert.deepEqual(count,base.count);
    const packed=prior.charge(count,g);
    const pools={};
    for(const H of roles){
      pools['old/'+H]=price(old[H],H,g,limit);
      pools['new/'+H]=price(output[H],H,g,limit);
    }
    const aux=Object.values(pools);
    if(useOrbit)pools.orbit=price(bits,'A',g,limit);
    const all=Object.values(pools);
    const main=combine(packed.main,pools.orbit?.gen??amount());
    const other=combine(kept,...aux.map(x=>x.gen));
    const bitAdjust=combine(...all.map(x=>x.adjust)),adjust=combine(packed.adjust,bitAdjust);
    const calls=combine(fixedCalls,packed.calls,...all.map(x=>x.calls));
    const {conversion,online,reserve}=base;
    const body=combine(main,other,adjust,conversion,online),cold=body.total+reserve;
    const bitBatches=sum(all,x=>x.b),units=sum(all,x=>x.n);
    assert.equal(units,old.total+output.total+(useOrbit?bits:0));
    assert.equal(cold,base.cold-base.main.total-base.adjust.total-base.other.total+
      packed.main.total+packed.adjust.total+kept.total+sum(all,x=>x.payload.total));
    const archived=r.cases.find(x=>x.name===mode+g);
    if(archived)assert.equal(cold,archived.cold-16*(nc+output.total+units)+sum(all,x=>x.payload.total));
    assert.equal(calls.total%10624,0);
    const budget=r.target-conversion.total-online.total-reserve;
    const priorError=r.cases.find(x=>x.name==='flat'+g).added;
    // Round 03 uses the same per-block numerator for each fixed g.
    const tableNum=BigInt(priorError.numerator)*BigInt(packed.batches)/BigInt(flat.packed.batches);
    const bitError=bound(g,bitBatches);
    const totalNum=tableNum+(BigInt(bitError.numerator)<<128n);
    const upper=String((totalNum*10n**32n+(1n<<512n)-1n)>>512n);
    return {mode,g,limit,count,units,pools,bitBatches,tableBatches:packed.batches,
      tableGen:packed.main,tableAdjust:packed.adjust,bitAdjust,main,other,adjust,conversion,online,
      reserve,body,cold,saved03:flat.cold-cold,saved35:r.v35-cold,calls,numCalls:calls.total/10624,
      withCalls:cold+calls.total,budget,overTarget:cold-r.target,
      bitError,tableAndBitLocalUpperTimes1e32:upper};
  }
  const cases=[scenario('flat',2,8192),scenario('flat',2,65536),scenario('flat',2,655360),
    scenario('orbit',2,655360),scenario('flat',3,655360),scenario('orbit',3,655360)];
  const prices=[2,3].map(g=>{
    const [f,o]=cases.filter(x=>x.g===g&&x.limit===655360);
    const margin=f.cold-o.cold+o.pools.orbit.payload.total;
    return {g,bits,margin,breakEvenBPerBit:margin/bits,actual:o.pools.orbit.payload.total/bits,
      breakEvenWithCalls:(f.withCalls-o.withCalls+o.pools.orbit.withCalls)/bits};
  });
  return {scope:'full test, bytes sent per direction, conditional, no primary run',shape:{...r.shape,P},
    target:r.target,v35:r.v35,flat03:flat.cold,flat03WithCalls:flat.withCalls,
    holderCounts:groups,old,output,nc,nr,fields,rot,tree,kept,before,direct,
    directCold,directCalls,directWithCalls:directCold+directCalls.total,
    fieldCalls,bRot,treeCalls:K,fixedCalls,cases,prices,
    unknown:['joint active implementation and fixed-scalar consistency','actual setup, transport, orchestration and headers',
      'security costs of concrete primitives, physical hosts and runtime']};
}
module.exports={build,price,bound};
if(require.main===module){
  const s=build(),arg=process.argv[2],file=path.join(__dirname,'budget04.json');
  assert([undefined,'--check','--write'].includes(arg));
  if(arg==='--write')fs.writeFileSync(file,JSON.stringify(s,null,2)+'\n');
  if(arg==='--check')assert.deepEqual(JSON.parse(fs.readFileSync(file,'utf8')),s);
  console.table(s.cases.map(x=>({mode:x.mode,g:x.g,limit:x.limit,main:x.main.total,other:x.other.total,
    adjust:x.adjust.total,cold:x.cold,b:x.bitBatches,calls:x.numCalls,withCalls:x.withCalls})));
}
