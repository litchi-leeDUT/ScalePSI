'use strict';
// Auxiliary generation and consumption follow round 02 direct. Remove
// only the archived single-bucket table counts and use its own pool.
const {vec,decode}=require('../base/lab/field02.cjs');
const {randomBytes}=require('node:crypto');
const {requireOK:check}=require('../base/lab/config05.cjs');
const {layout}=require('../base/lab/protocol05.cjs');
const {extend,correlated}=require('../base/lab/ot09.cjs');
const {recipe,bank,byteCode,trees}=require('../base/lab/ports09.cjs');
const {domain,transfer,linear}=require('../base/lab/lines06.cjs');
const {supply,bitProducts,embedding}=require('../base/lab/supply06.cjs');
const {fixed}=require('./fixed01.cjs');
const {session,scoped}=require('./vole02.cjs');
const {shape,pool:tablePool,convert}=require('./columns03.cjs');
const fresh=()=>decode(randomBytes(16),1)[0];
const oldNarrow=x=>/^old\/[AB]\/(bit|key127)$/.test(x.label);
async function generate(io,n,key,omega,{count}){
  const plan=recipe(n),rot={},bits={},local={},raw={};
  const take=session(io,key,omega);
  for(const row of plan)if(/^old\/[AB]\/field$/.test(row.label))row.count-=count[row.label.split('/')[1]];
  for(const V of ['A','B']){
    let a=0,b=0;
    for(const x of plan)if(x.sender===V&&x.width!==128){
      if(oldNarrow(x))b+=x.count*x.width;
      else a+=x.count*(x.width||1);
    }
    rot[V]=await extend(io,V,a);
    bits[V]=await fixed(scoped(io,'old/bits'),V,b,V===io.role?key:undefined);
  }
  for(const x of plan){
    const {label,sender:V,count,width}=x;
    if(!width){raw[label]=rot[V].take(count);continue;}
    if(width===128){
      const rows=await take(label,V,count);
      if(label.endsWith('/field'))local[label]=rows;else raw[label]=rows;
    }else if(oldNarrow(x))local[label]=bank(bits[V].take(count,width));
    else{
      check(label==='tree0'||/^new\/[AB]\/(bit|key127)$/.test(label),'unknown port');
      const delta=io.role!==V?undefined:label==='tree0'?fresh():omega;
      const rows=await correlated(io,rot[V],V,label,count,width,delta);
      if(label==='tree0')raw[label]={rows,delta};else local[label]=bank(rows);
    }
  }
  for(const V of ['A','B']){rot[V].exhaust();bits[V].exhaust();}
  return {
    lines:(id,p,space,m)=>local[id+'/'+p+'/'+space].take(m),
    port(label){
      check(Object.hasOwn(raw,label),'spent port');
      const x=raw[label];delete raw[label];return x;
    },
    exhaust(){
      for(const b of Object.values(local))b.exhaust();
      check(!Object.keys(raw).length,'unused port');
    }
  };
}
async function offline(io,n,key,omega,g=3){
  const params=shape([n],n,'flat',g);
  const ports=await generate(io,n,key,omega,params);
  const table=await tablePool(io,key,params);
  await io.agree('ports');
  io.advance('preprocess');
  const old=domain(io,ports,'old',key),next=domain(io,ports,'new',omega);
  const C=byteCode(),code=embedding(),circuit=layout(n);
  const count=Math.ceil(circuit.pairs.length/32)+Math.ceil(circuit.triples.length/32);
  const pool=await supply(old,C,ports,count);
  const bank=old.bits(193*n);
  await bitProducts(old,pool,code,'pair',bank,circuit.pairs);
  await bitProducts(old,pool,code,'triple',bank,circuit.triples);
  pool.exhaust();
  const gate=bank.map(old.join),unit=vec(128,j=>1n<<BigInt(j));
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
module.exports={offline};
