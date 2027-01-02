'use strict';
// Count bytes at the sender. Native generator and deployment costs remain unknown.
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const roles=['A','B'],peer=p=>p==='A'?'B':'A';
const amount=(A=0,B=0)=>({A,B,total:A+B});
const sum=xs=>xs.reduce((a,x)=>a+x,0);
const combine=(...xs)=>amount(...roles.map(p=>sum(xs.map(x=>x[p]))));
const add=(d,p,n)=>{d[p]+=n;d.total+=n;};
// Local ideal-COT/anchor and labelled RO games only. Normalized prefixes
// and the query cap in *each* comparison are hypotheses, not measurements.
function added(g,batches){
  const G=2n**40n,q=2n**128n,den=2n**512n;
  const pairs=BigInt(31*g*32640);
  const terms={
    slope:pairs**17n,point:den/q**BigInt(g),
    mix:den/(2n*2n**BigInt(64*(g-1))),
    codeTreeMatch:(3n*G+4n)*(den/q),earlyOrGuess:(4n*G+4n)*(den/(q*q))
  };
  const num=BigInt(batches)*Object.values(terms).reduce((a,b)=>a+b,0n);
  assert(terms.slope*2n**138n<den);
  const upper=(num*10n**32n+den-1n)/den;
  return {queryAssumption:Number(G),denominatorPower:512,
    perBlock:Object.fromEntries(Object.entries(terms).map(([k,v])=>[k,String(v)])),
    numerator:String(num),upperTimes1e32:String(upper)};
}
function charge(count,g,limit=50000){
  assert([2,3].includes(g)&&Number.isSafeInteger(limit)&&limit>0&&limit<=50000);
  const main=amount(),adjust=amount(),calls=amount(),chunks={},parts={};
  for(const H of roles){
    const V=peer(H),n=count[H],b=chunks[H]=Math.ceil(n/limit);
    assert(Number.isSafeInteger(n)&&n>0);
    const cot=16*248*g*b,anchor=2048*b,tree=112*31*g*b,rs=15*g*n;
    const align=16*(g-1)*n,sacrifice=65*(31*g-16)*b;
    const syndrome=1935*g*b,seed=32*b,response=64*(16+31*g)*b;
    const mix=16*g*b,match=64*b;
    parts[H]={cot,anchor,tree,rs,align,sacrifice,syndrome,seed,response,mix,match};
    add(main,V,cot);add(main,H,anchor+tree+rs);
    add(adjust,H,align+sacrifice+response+48*b);
    add(adjust,V,syndrome+seed+mix+16*b);
    // Both fixed calls include both base messages and tail verification.
    add(calls,H,10624*b);add(calls,V,10624*b);
    assert.equal(sum(Object.values(parts[H])),(31*g-16)*n+
      b*(3968*g+2048+3472*g+65*(31*g-16)+1935*g+32+64*(16+31*g)+16*g+64));
  }
  return {limit,g,main,adjust,parts,chunks,batches:chunks.A+chunks.B,calls};
}
function build(){
  const {summary:r,list}=require('./field02.cjs').build();
  const base=r.shared,{n,N,D,K}=r.shape,C=D*K,L=D*N+C;
  assert.deepEqual([n,N,D,K],[65536,66048,229,1024]);
  const odd=Math.ceil(D/2),expand=Math.ceil(Math.floor(D/2)/2),single=odd-expand;
  const bits=N*128*expand,all=amount(C+N*single+L+N+K,C+1+L);
  assert.deepEqual([all.A,all.B],[list[0].main,list[2].main]);
  assert.equal(base.main.total,all.total*2048+bits*16);
  const old={main:base.main,other:base.other,adjust:base.adjust,conversion:base.conversion,
    online:base.online,reserve:base.reserve,cold:base.cold,withCalls:base.withCalls};
  function row(name,mode,g,limit){
    const flat=mode==='flat',st=mode==='st';
    const count=st?amount(L,L):flat?amount(2*L+N+K,C+1+L):all;
    const dense=st?amount(all.A-L,all.B-L):amount();
    const usedBits=flat?0:bits;
    const packed=charge(count,g,limit);
    const main=combine(packed.main,amount(2048*dense.A+16*usedBits,2048*dense.B));
    const adjust=packed.adjust,other=base.other,online=base.online,reserve=base.reserve;
    const conversion=combine(base.conversion,amount(flat?16*N*(D-odd):0));
    const body=combine(main,other,adjust,conversion,online),cold=body.total+reserve;
    // Remove packed rows before rounding. Retained bits follow the prior pooled policy.
    const calls={...packed.calls},pools=[];
    for(const x of base.pieces){
      const H=peer(x.V);
      let coords=x.coords;
      if(x.name==='old/k'+x.V)coords-=128*(all[H]-dense[H]);
      if(x.name==='bits/B'&&flat)coords-=bits;
      const c=Math.ceil(coords/(x.name.startsWith('rot/')||x.name.startsWith('bits/')?900000:7031*128));
      assert(coords>0&&coords%8===0);
      add(calls,H,6336*c);add(calls,x.V,4288*c);
      pools.push({name:x.name,coords,calls:c});
    }
    const numCalls=sum(pools.map(x=>x.calls))+2*packed.batches;
    assert.equal(calls.total,numCalls*10624);
    assert.equal(cold,base.cold-base.main.total+main.total+adjust.total+conversion.total-base.conversion.total);
    const budget=r.target-conversion.total-online.total-reserve;
    // Nominal price p for the W output, including its per-batch adjustments.
    const replace=base.main.total-2048*dense.total-16*usedBits;
    const equal02=(replace-(conversion.total-base.conversion.total))/count.total;
    const effective=(packed.main.total+adjust.total)/count.total;
    return {name,mode,count,retainedDense:dense,usedBits,packed,added:added(g,packed.batches),main,other,adjust,conversion,online,
      reserve,body,cold,pools,numCalls,calls,withCalls:cold+calls.total,
      saved02:base.cold-cold,saved35:r.v35-cold,effective,equal02,budget,
      remainingAfterTable:budget-main.total-adjust.total,extraOverTarget:cold-r.target};
  }
  const cases=[row('ST3','st',3),row('orbit3','orbit',3),row('flat3','flat',3),
    row('flat2','flat',2),row('flat3-7031','flat',3,7031)];
  return {scope:'conditional full-mode payload, B; no deployment or primary-size measurement',
    shape:{n,N,D,K,C,L,odd,expand,single,bits},v35:r.v35,old,target:r.target,cases,
    unknown:['active joint implementation and setup beyond modeled calls','transport, headers and scheduling',
      'native W/bit/OT prices, full-scale runtime and memory']};
}
module.exports={build,charge};
if(require.main===module){
  const s=build(),arg=process.argv[2],file=path.join(__dirname,'budget03.json');
  assert([undefined,'--check','--write'].includes(arg));
  if(arg==='--write')fs.writeFileSync(file,JSON.stringify(s,null,2)+'\n');
  if(arg==='--check')assert.deepEqual(JSON.parse(fs.readFileSync(file,'utf8')),s);
  console.table(s.cases.map(x=>({name:x.name,main:x.main.total,other:x.other.total,adjust:x.adjust.total,
    conversion:x.conversion.total,online:x.online.total+x.reserve,cold:x.cold,batches:x.packed.batches,
    calls:x.numCalls,withCalls:x.withCalls})));
}
