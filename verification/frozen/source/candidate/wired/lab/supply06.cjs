'use strict';
const {vec,mul}=require('../base/lab/field02.cjs');
const {requireOK:check}=require('../base/lab/config05.cjs');
const {byteRows}=require('./rot06.cjs');
const {maskLine}=require('./narrow06.cjs');
const {opening}=require('../base/lab/protocol05.cjs');
const {roles,add,scale,value,pair,plus,weighted}=require('../base/lab/lines06.cjs');

async function supply(d,C,ports,m){
  const {io,id,send,coin,bind,guard,shift,quadratic,constant}=d;
  const A=io.role==='A';
  const raw=await byteRows(io,C,id,m,ports.port(id+'/rot'));
  const f=ports.port(id+'/alpha'),r=ports.port(id+'/beta');
  const blindB=await send('blindB','B',m,A?null:raw.right.map((b,i)=>b^f.rows[i].v));
  const v=await coin('shiftA',2*m);
  const X=raw.left.map((x,i)=>x^mul(v[i],f.delta));
  const blindA=await send('blindA','A',2*m,X.map((x,i)=>x^r.rows[i].v));
  const u=await coin('shiftB',m);
  const Y=raw.right.map((y,i)=>y^mul(u[i],r.delta));
  const share=raw.shares.map((z,j)=>{
    const i=j>>1;
    const k0=f.rows[i].t^(A?mul(f.delta,blindB[i]):0n);
    const k1=r.rows[j].t^(A?0n:mul(r.delta,blindA[j]));
    return z^mul(v[j],k0)^mul(u[i],k1);
  });
  const a=await bind('a','A',2*m,X),s=await bind('s','A',2*m,share);
  const t=await bind('t','B',2*m,share),b=await bind('b','B',m,Y);
  const [lambda]=await coin('lambda',1);
  const fold=(w,i)=>add(w[2*i],scale(w[2*i+1],lambda));
  const W=vec(m,i=>fold(a,i)),open=await send('z','A',m,W.map(value));
  await guard('aux',W.flatMap((w,i)=>[shift('A',w,open[i]),
    add(add(fold(s,i),fold(t,i)),scale(b[i],open[i]))]));
  let cursor=0;
  // mode is fixed by the public circuit, never by a private value.
  async function multiply(label,x,y,mode='both'){
    check(['both','A'].includes(mode),'product mode');
    const n=x.length,start=cursor,both=mode==='both',width=both?2:1,size=n*width;
    check(n>0&&y.length===n&&cursor+size<=m,'supply cursor');
    if(!both)check(x.every(w=>w.B.v===0n&&w.B.t===0n),'left is not A-only');
    cursor+=size;
    const local={};
    for(const owner of both?roles:['A']){
      const left=x.map(w=>w[owner]),right=y.map(w=>w[owner]);
      const z=io.role===owner?left.map((w,i)=>mul(w.v,right[i].v)):null;
      local[owner]=await bind(label+'/local'+owner,owner,n,z);
      await quadratic(label+'/'+owner,owner,left,right,local[owner]);
    }
    const l=vec(size,i=>add((i%width?y:x)[Math.floor(i/width)].A,a[2*(start+i)+1]));
    const v=vec(size,i=>add((i%width?x:y)[Math.floor(i/width)].B,b[start+i]));
    const dx=await send(label+'/dx','A',size,l.map(value));
    const dy=await send(label+'/dy','B',size,v.map(value));
    await guard(label+'/diff',l.flatMap((w,i)=>[shift('A',w,dx[i]),shift('B',v[i],dy[i])]));
    const out=vec(n,i=>pair(local.A[i],local.B?.[i]));
    for(let i=0;i<size;i++){
      const c=start+i,j=2*c+1,p=Math.floor(i/width);
      const left=add(add(s[j],scale(a[j],dy[i])),constant('A',mul(dx[i],dy[i])));
      const right=add(t[j],scale(b[c],dx[i]));
      out[p]=plus(out[p],pair(left,right));
    }
    return out;
  }
  return {multiply,exhaust:()=>check(cursor===m,'unused columns')};
}
async function decodeProducts(d,pool,code,kernels,name,x,y,mode='both'){
  const h=Math.ceil(x.length/32);
  check(x.length===y.length,'pack shape');
  const pack=v=>vec(h,i=>weighted(v.slice(32*i,32*i+32),code.enc));
  const z=await pool.multiply(name,pack(x),pack(y),mode);
  const bits=d.bits(32*h);
  const mask=roles.map(r=>kernels[r].take(h).map((k,i)=>
    maskLine(k,bits.slice(i*32,i*32+32).map(w=>w[r]),code)));
  const masked=z.map((w,i)=>d.join(plus(w,pair(mask[0][i],mask[1][i]))));
  const open=await opening(d.io,d.key,'old/'+name+'/decode',masked,true);
  const out=[];
  for(let i=0;i<h;i++){
    const word=code.decode(open[i]);
    for(let j=0;j<32&&out.length<x.length;j++){
      out.push(plus(bits[i*32+j],pair(d.constant('A',(word>>BigInt(j))&1n))));
    }
  }
  return out;
}

// A controls the fixed-length network. All reverse inputs at the first
// inverse stage are public labels. Subsequent stages still prove products.
async function route(d,pool,code,kernels,work,controls){
  const n=work.length/2,L=2*Math.log2(2*n)-1;
  check(Number.isInteger(L)&&n>=32&&controls.length===L,'network size');
  const stride=l=>2**Math.min(l,L-1-l),low=(i,s)=>i+Math.floor(i/s)*s;
  const ctrl=[],idx=vec(2*n,i=>d.constant('A',BigInt(i)));
  work=work.slice();
  for(let l=0;l<L;l++){
    const s=stride(l),tag='route'+l;
    const b=await d.bind(tag+'/controls','A',n,controls[l],'bit');
    ctrl.push(b);
    const y=vec(n,i=>plus(work[low(i,s)],work[low(i,s)+s]));
    const z=await decodeProducts(d,pool,code,kernels,tag,b.map(w=>pair(w)),y,'A');
    for(let i=0;i<n;i++){
      const j=low(i,s);
      work[j]=plus(work[j],z[i]);work[j+s]=plus(work[j+s],z[i]);
    }
  }
  for(let l=L-1;l>=0;l--){
    const s=stride(l),tag='index'+l;
    let z;
    if(l===L-1)z=ctrl[l].map(w=>scale(w,BigInt(s)));
    else{
      const y=vec(n,i=>add(idx[low(i,s)],idx[low(i,s)+s]));
      const product=d.io.role==='A'?y.map((w,i)=>mul(w.v,ctrl[l][i].v)):null;
      z=await d.bind(tag,'A',n,product);
      await d.quadratic(tag,'A',ctrl[l],y,z);
    }
    for(let i=0;i<n;i++){
      const j=low(i,s);
      idx[j]=add(idx[j],z[i]);idx[j+s]=add(idx[j+s],z[i]);
    }
  }
  return {work,idx};
}
module.exports={supply,decodeProducts,route};
