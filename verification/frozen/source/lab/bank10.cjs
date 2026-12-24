'use strict';
// Private one-use W banks. Preflight the entire public reservation before OT.
// No backing files, no full-pool JS arrays, and no implicit retry.
const assert=require('node:assert/strict');
const {Q}=require('../base/lab/field02.cjs');
const {word}=require('./barrier07.cjs');
function put(buf,p,x){
  assert(typeof x==='bigint'&&0n<=x&&x<Q);
  buf.writeBigUInt64LE(BigInt.asUintN(64,x),p);
  buf.writeBigUInt64LE(x>>64n,p+8);
}
function bank(role,blocks,budget){
  assert(['A','B'].includes(role)&&Number.isSafeInteger(budget)&&budget>0);
  const plan=blocks.filter(b=>b.name.startsWith('main/'));
  assert(plan.length);
  const pools=new Map(),pending=new Map();
  let bytes=0,index=0,state='loading';
  for(const b of plan){
    const {H,n}=b;
    assert(b.kind==='field'&&b.name==='main/'+H&&['A','B'].includes(H));
    const p=pools.get(H)??{pages:[],cursor:0,count:0,at:0,stride:H===role?32:16};
    assert(b.at===p.count&&Number.isSafeInteger(n)&&n>0);
    p.count+=n;bytes+=p.stride*n;pools.set(H,p);pending.set(H,b.count);
  }
  for(const [H,n] of pending)assert.equal(pools.get(H).count,n);
  assert(Number.isSafeInteger(bytes)&&bytes<=budget,'main bank budget');
  const stats={bytes,peak:0,live:0,used:0,wiped:0};
  function wipe(z,a,b){
    z.fill(0,a,b);stats.wiped+=b-a;stats.live-=b-a;
  }
  function abort(){
    for(const p of pools.values()){
      for(let j=p.cursor;j<p.pages.length;j++){
        const z=p.pages[j];wipe(z,j===p.cursor?p.at:0,z.length);
      }
      p.pages=[];p.cursor=0;
    }
    state='closed';
  }
  function lines(id,H,space,n){
    const p=pools.get(H);
    assert(state==='ready'&&id==='old'&&space==='field'&&p&&
      Number.isSafeInteger(n)&&n>0&&n<=p.count,'unavailable main rows');
    const out=[];
    while(out.length<n){
      const z=p.pages[p.cursor],a=p.at,end=Math.min(z.length,a+p.stride*(n-out.length));
      for(;p.at<end;p.at+=p.stride)
        out.push({t:word(z,p.at),v:H===role?word(z,p.at+16):0n});
      wipe(z,a,end);
      if(end===z.length){p.pages[p.cursor++]=null;p.at=0;}
    }
    p.count-=n;stats.used+=n;
    return out;
  }
  return {
    abort,stats:()=>({...stats,state}),ports:{lines},
    put(b,rows){
      try{
        assert(state==='loading'&&rows.length===b.n,'main order');
        assert.deepEqual(b,plan[index],'main order');
        const p=pools.get(b.H),z=Buffer.alloc(b.n*p.stride);
        p.pages.push(z);stats.live+=z.length;stats.peak=Math.max(stats.live,stats.peak);
        for(let i=0;i<b.n;i++){
          const {v,t}=rows[i];put(z,p.stride*i,t);
          if(b.H===role)put(z,p.stride*i+16,v);else assert(v===0n);
        }
        index++;
      }catch(e){abort();throw e;}
    },
    async confirm(io){
      try{
        assert(state==='loading'&&index===plan.length&&io.role===role&&io.phase===1,'incomplete main bank');
        state='checking';await io.agree('ports');
        assert(state==='checking');state='ready';
      }catch(e){abort();throw e;}
    },
    exhaust(){
      assert(state==='ready'&&stats.wiped===bytes&&stats.live===0,'unused main rows');
      state='closed';
    }
  };
}
module.exports={bank};
