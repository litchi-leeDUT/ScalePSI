'use strict';
// Test the right inverses on all basis vectors and execute the actual
// restriction helper for every direction on reduced body length + full tail.
const assert=require('node:assert/strict');
const {embedding}=require('./frozen/source/base/lab/supply06.cjs');
const {maps,widths,restrict,tail}=require('./frozen/source/candidate/wired/lab/narrow06.cjs');
const {mul}=require('./frozen/source/candidate/wired/base/lab/field02.cjs');
const plan=require('./layout42.json'), code=embedding();
function rank(xs){
  const basis=new Map();
  for(let z of xs)while(z){
    const b=z&-z;
    if(!basis.has(b)){basis.set(b,z);break;}
    z^=basis.get(b);
  }
  return basis.size;
}
async function test(src,index){
  const spec={...src,n:5}, w=widths[spec.kind];
  const {D,J}=maps(spec.kind,code);
  const base=Array.from({length:128},(_,i)=>1n<<BigInt(i));
  for(const x of base.slice(0,w))assert.equal(D(J(x)),x);
  const rem=base.map(x=>x^J(D(x)));
  assert(rem.every(x=>D(x)===0n));
  assert.equal(rank(rem),128-w);assert.equal(rank([...rem,...base.slice(0,w).map(J)]),128);
  const raw=Array.from({length:spec.n+tail},(_,i)=>({
    v:(1n<<127n)^BigInt(i+173)*919n,t:BigInt(i+3)*237n}));
  const H=spec.H,V=H==='A'?'B':'A',k=index%3===0?0n:BigInt(919+index);
  const tapes={[H]:raw,[V]:raw.map(({v,t})=>({v:0n,t:t^mul(k,v)}))};
  const inbox=new Map();
  function io(role){return {role,phase:1,sid:'a'.repeat(64),async frame(tag,from,len,v){
    if(!inbox.has(tag))inbox.set(tag,Promise.withResolvers());
    if(role===from){assert.equal(v.length,len);inbox.get(tag).resolve(Buffer.from(v));}
    return inbox.get(tag).promise;
  }}}
  const [holder,checker]=await Promise.all([H,V].map(r=>restrict(io(r),r===V?k:undefined,spec,tapes[r],code)));
  assert.equal(inbox.size,3);assert.equal(holder.length,spec.n);assert.equal(checker.length,spec.n);
  holder.forEach(({v,t},j)=>{
    assert.equal(D(v),0n);assert.equal(v,raw[j].v^J(D(raw[j].v)));
    assert.equal(t^mul(k,v),checker[j].t);
  });
  console.log('PASS',H,spec.kind,'image',w,'kernel',rank(rem),'tail',tail);
}
(async()=>{assert.equal(plan.pools.length,6);for(const [i,x] of plan.pools.entries())await test(x,i)})()
 .catch(e=>{console.error(e);process.exitCode=1});
