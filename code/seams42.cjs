'use strict';
// Keep the real block-local address and global destination index in branches().
// Select every 248-element tuple split over two blocks. Compact only whole
// tuples for byteRows(), which acts separately on each such tuple.
const assert=require('node:assert/strict');
const {config}=require('./frozen/plan38.cjs');
const lab='./frozen/source/candidate/wired/';
const {branches,byteRows}=require(lab+'lab/rot06.cjs');
const {byteCode}=require(lab+'base/lab/ports09.cjs');
const {mul}=require(lab+'base/lab/field02.cjs');
const C=byteCode();
const cfg=config();
async function audit(id){
  const list=cfg.blocks.filter(b=>b.name===id+'/rot');
  const n=list.reduce((s,b)=>s+b.n,0);
  assert.equal(n,248*(id==='old'?1103712:65536));
  const cuts=list.filter(b=>b.at%248);
  const indices=new Set(cuts.map(b=>Math.floor(b.at/248)));
  assert.equal(indices.size,cuts.length);
  const dest={first:{},second:{},picked:{},choice:{}},positions=[];
  const byBlock=list.map(()=>[]);
  for(const j of indices)for(let i=0;i<248;i++){
    const g=248*j+i,l=list.findIndex(b=>b.at<=g&&g<b.at+b.n);
    assert(l>=0);byBlock[l].push(g-list[l].at);positions.push(g);
  }
  for(const [l,b] of list.entries()){
    if(!byBlock[l].length)continue;
    const k=l%13===0?0n:(BigInt(45+l)<<86n)^BigInt(l+1);
    const salt=Buffer.alloc(32,l%256);
    const entries=holder=>({*entries(){
      for(const i of byBlock[l]){
        const v=BigInt(((i*17+l)^(i>>4)^(i>>6))&1);
        const t=(BigInt(b.at+i)<<65n)^BigInt(i+9);
        yield [i,{v:holder?v:0n,t:holder?t^(v*k):t}];
      }
    }});
    branches(entries(false),k,b.addr,salt,dest,b.at);
    branches(entries(true),undefined,b.addr,salt,dest,b.at);
  }
  for(const k of Object.keys(dest))assert.equal(Object.keys(dest[k]).length,positions.length);
  for(const i of positions)assert.equal(dest.picked[i],dest.choice[i]?dest.second[i]:dest.first[i]);
  const data=Object.fromEntries(Object.entries(dest).map(([k,v])=>[k,positions.map(i=>v[i])]));
  const inbox={};
  function io(role){return {role,async frame(tag,from,len,value){
    const p=inbox[tag]??=Promise.withResolvers();
    if(role===from){assert.equal(value.length,len);p.resolve(Buffer.from(value));}
    return p.promise;
  }}}
  const [A,B]=await Promise.all(['A','B'].map(r=>byteRows(io(r),C,id,indices.size,data)));
  assert.equal(A.left.length,2*indices.size);assert.equal(B.right.length,indices.size);
  for(let i=0;i<A.left.length;i++)assert.equal(A.shares[i]^B.shares[i],mul(A.left[i],B.right[i>>1]));
  assert.equal(indices.size,id==='old'?510:30);
  return [id,indices.size,positions.length,A.left.length];
}
(async()=>{for(const id of ['old','new'])console.log('PASS',...(await audit(id)))})()
 .catch(e=>{console.error(e);process.exitCode=1});
