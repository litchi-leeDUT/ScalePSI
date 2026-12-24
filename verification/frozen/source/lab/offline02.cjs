'use strict';
const crypto=require('node:crypto');
const {vec,encode,decode,inverses,mul}=require('../base/lab/field02.cjs');
const {requireOK:check}=require('../base/lab/config05.cjs');
const {layout}=require('../base/lab/protocol05.cjs');
// Frozen offline09 consumer body. Change only the generator import.
const {generate}=require('./vole02.cjs');
const {byteCode,trees}=require('../base/lab/ports09.cjs');
const {domain,transfer,add,scale,linear,fold,value}=require('../base/lab/lines06.cjs');
const {supply,bitProducts,embedding}=require('../base/lab/supply06.cjs');

// Single bucket. One independent field line per power (no orbit folding).
// The column-major table is transposed at the online boundary.
async function table(d,C,ports,n){
  const {io,coin,bind,send,shift,lines,guard,own,quadratic,constant}=d;
  const A=io.role==='A',h=n+1,L=n*h;
  const raw=await trees(io,C,n,ports.port('tree0'));
  const b=await bind('table/b','B',n,raw.right);
  const [beta]=await bind('table/key','B',1,[d.key]);
  const v=await coin('table/project',L);
  function project(a){
    return vec(L,i=>{
      const c=Math.floor(i/h);
      return a[i+c]^mul(v[i],a[(h+1)*c+h]);
    });
  }
  const a=A?project(raw.left):[],share=project(raw.shares);
  const pads=lines('A',L),length=32+16*(L+n*(n-1));
  const hash=b=>crypto.createHash('sha256').update('SP06/'+io.sid+'/old/table/left/A/'+n+'/').update(b).digest();
  let opening,roots;
  if(A){
    roots=a.slice(1,h);
    check(roots.every(Boolean),'zero root');
    const powers=roots.slice(),corr=[];
    for(let c=1;c<n;c++)for(let i=0;i<n;i++){
      powers[i]=mul(powers[i],roots[i]);
      corr.push(powers[i]^a[h*c+i+1]);
    }
    opening=Buffer.concat([crypto.randomBytes(32),encode(a.map((x,i)=>x^pads[i].v)),encode(corr)]);
  }
  const commit=await io.frame('table/seal','A',32,A?hash(opening):null);
  const u=await coin('table/shift',n);
  // Alice uses m and Bob K of the still unshifted pad. Bob binds all
  // shifted right rows before Alice releases even the first offset.
  const shifted=share.map((x,i)=>x^mul(u[Math.floor(i/h)],pads[i].t));
  const t0=await bind('table/t0','B',L,shifted);
  const reveal=await io.frame('table/left','A',length,opening);
  check(hash(reveal).equals(commit),'left commitment');
  const off=decode(reveal.subarray(32,32+16*L),L);
  const corr=decode(reveal.subarray(32+16*L),n*(n-1));
  const x=pads.map((w,i)=>shift('A',w,off[i]));
  const s=await bind('table/s','A',L,shifted);
  const T=t0.map((w,i)=>add(w,scale(beta,mul(u[Math.floor(i/h)],off[i]))));
  const B=b.map((w,i)=>add(w,scale(beta,u[i])));
  const inv=await bind('table/inverse','A',n,A?inverses(roots):null);
  const [lambda]=await coin('table/lambda',1);
  const column=(w,c)=>fold(w.slice(c*h,c*h+h),lambda);
  const folded=vec(n,c=>column(x,c)),z=await send('table/z','A',n,folded.map(value));
  await guard('table/raw',folded.flatMap((w,c)=>[shift('A',w,z[c]),
    add(column(s,c),add(column(T,c),scale(B[c],z[c])))]));
  const p=[],prod=[],lhs=[],rhs=[],out=[];
  for(let i=0;i<n;i++){
    const root=x[i+1];
    lhs.push(root);rhs.push(inv[i]);out.push(constant('A',1n));
    for(let c=0;c<n;c++){
      const j=c*h+i+1,delta=c?corr[(c-1)*n+i]:0n;
      const pw=shift('A',x[j],delta);
      if(c){lhs.push(root);rhs.push(p.at(-1));out.push(pw);}
      p.push(pw);
      prod.push(own(add(s[j],add(T[j],scale(B[c],delta)))));
    }
  }
  await quadratic('table/power','A',lhs,rhs,out);
  return {p:p.map(own),prod,B:B.map(own)};
}
async function offline(io,n,key,omega,mode='direct'){
  const ports=await generate(io,n,key,omega,mode);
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
  const main=await table(old,C,ports,n);
  const yPad=old.lines('B',n,'key127').map(old.own),h=old.lines('B',n).map(old.own);
  ports.exhaust();
  return {...main,xPad:q.map(old.own),yPad,h,gate,oldBit:bits.map(old.join),
    outQ:x.map(next.join),outBit:y.map(next.join),outProduct:product.map(next.join),entry,circuit};
}
module.exports={offline};
