'use strict';
const assert=require('node:assert/strict');
const {vec}=require('../base/lab/field02.cjs');
const {layout}=require('../base/lab/protocol05.cjs');
const {recipe,bank,byteCode,trees}=require('../base/lab/ports09.cjs');
const {domain,transfer,linear}=require('../base/lab/lines06.cjs');
const {supply,bitProducts,embedding}=require('../base/lab/supply06.cjs');
const {shape,convert}=require('./columns03.cjs');
const {session}=require('./backend05.cjs');
const {lift}=require('./bits04.cjs');

// Each label is claimed exactly once. Combine the 127-bit inputs with the
// bit pool, but never with a full-width field pool. Only for the small graph.
function requests(n){
  const p=shape([n],n),req=new Map();
  for(const {label,count,width,sender} of recipe(n)){
    const [id,H,type]=label.split('/');
    const name=width===127?id+'/'+H+'/bit':label;
    const m=count-(type==='field'&&id==='old'?p.count[H]:0);
    assert(m>0);
    if(!req.has(name))req.set(name,{name,sender,count:0});
    const x=req.get(name);assert.equal(x.sender,sender);
    x.count+=width===127?127*m:m;
  }
  for(const H of ['A','B'])req.set('main/'+H,{name:'main/'+H,sender:H==='A'?'B':'A',count:p.count[H]});
  return [...req.values()];
}
async function offline(io,n,key,omega,g=2){
  const params=shape([n],n,'flat',g),take=session(io,key,omega,{g});
  const raw={},local={},main={};
  for(const {name,count} of requests(n)){
    const b=await take(name,count),[id,H,type]=name.split('/');
    if(id==='main')main[H]=bank(b.rows);
    else if(type)local[name]=bank(b.rows);
    else raw[name]=b;
  }
  const ports={
    lines:(id,H,space,m)=>{
      if(space==='key127')return vec(m,()=>lift(local[id+'/'+H+'/bit'].take(127)));
      return local[id+'/'+H+'/'+space].take(m);
    },
    port(label){
      assert(Object.hasOwn(raw,label),'spent port');
      const p=raw[label];delete raw[label];return p;
    },
    exhaust(){assert(!Object.keys(raw).length);for(const b of Object.values(local))b.exhaust();}
  };
  const table={ports:{lines(id,H,space,m){
    assert(id==='old'&&space==='field');return main[H].take(m);
  }},exhaust(){main.A.exhaust();main.B.exhaust();}};
  await io.agree('ports');
  io.advance('preprocess');
  const old=domain(io,ports,'old',key),next=domain(io,ports,'new',omega);
  const C=byteCode(),code=embedding(),circuit=layout(n);
  const count=Math.ceil(circuit.pairs.length/32)+Math.ceil(circuit.triples.length/32);
  const pool=await supply(old,C,ports,count);
  const gates=old.bits(193*n);
  await bitProducts(old,pool,code,'pair',gates,circuit.pairs);
  await bitProducts(old,pool,code,'triple',gates,circuit.triples);
  pool.exhaust();
  const gate=gates.map(old.join),unit=vec(128,j=>1n<<BigInt(j));
  const entry=vec(n,i=>linear(gate.slice(193*i,193*i+128),unit));
  const q=old.lines('A',n,'key127'),bits=old.bits(n);
  const {x,y}=await transfer(old,next,q,bits);
  const output=await supply(next,C,ports,n);
  const product=await output.multiply('product',x,y);
  output.exhaust();
  const {left:a,right:b,shares:s}=await trees(io,C,n,ports.port('tree0'));
  const [{p,prod,B}]=await convert(io,key,[{a,b,s}],params,table);
  const yPad=old.lines('B',n,'key127').map(old.own),h=old.lines('B',n).map(old.own);
  ports.exhaust();
  return {p,prod,B,xPad:q.map(old.own),yPad,h,gate,oldBit:bits.map(old.join),
    outQ:x.map(next.join),outBit:y.map(next.join),outProduct:product.map(next.join),entry,circuit};
}
module.exports={offline,requests};
