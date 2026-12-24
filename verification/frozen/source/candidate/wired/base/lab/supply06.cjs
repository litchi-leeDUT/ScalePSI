'use strict';
const {vec,mul,pow,Q}=require('./field02.cjs');
const {requireOK:check}=require('./config05.cjs');
const {twoRows}=require('./ports06.cjs');
const {opening}=require('./protocol05.cjs');
const {roles,add,scale,value,pair,plus,weighted}=require('./lines06.cjs');

async function supply(d,C,ports,h){
  const {io,id,send,coin,bind,guard,shift,quadratic,constant}=d;
  const m=2*h,A=io.role==='A';
  const raw=await twoRows(io,C,id,m,ports.port(id+'/rot'));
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
  async function multiply(label,x,y){
    const n=x.length,start=cursor;
    check(n>0&&y.length===n&&cursor+2*n<=m,'supply cursor');
    cursor+=2*n;
    const local={};
    for(const owner of roles){
      const left=x.map(w=>w[owner]),right=y.map(w=>w[owner]);
      const z=io.role===owner?left.map((w,i)=>mul(w.v,right[i].v)):null;
      local[owner]=await bind(label+'/local'+owner,owner,n,z);
      await quadratic(label+'/'+owner,owner,left,right,local[owner]);
    }
    const l=vec(2*n,i=>add((i%2?y:x)[i>>1].A,a[2*(start+i)+1]));
    const v=vec(2*n,i=>add((i%2?x:y)[i>>1].B,b[start+i]));
    const dx=await send(label+'/dx','A',2*n,l.map(value));
    const dy=await send(label+'/dy','B',2*n,v.map(value));
    await guard(label+'/diff',l.flatMap((w,i)=>[shift('A',w,dx[i]),shift('B',v[i],dy[i])]));
    const out=vec(n,i=>pair(local.A[i],local.B[i]));
    for(let i=0;i<2*n;i++){
      const c=start+i,j=2*c+1;
      const left=add(add(s[j],scale(a[j],dy[i])),constant('A',mul(dx[i],dy[i])));
      const right=add(t[j],scale(b[c],dx[i]));
      out[i>>1]=plus(out[i>>1],pair(left,right));
    }
    return out;
  }
  return {multiply,exhaust:()=>check(cursor===m,'unused columns')};
}
// Pack32.cs linear product embedding. Complete the 32 decoding preimages
// by 96 independent kernel elements, so a field opening masks all bits.
function embedding(){
  let xi;
  for(let j=2;j<256;j++){
    const v=pow(BigInt(j),(Q-1n)/15n);
    if(pow(v,3)!==1n&&pow(v,5)!==1n){xi=v;break;}
  }
  check(xi&&pow(xi,15)===1n,'subfield');
  const enc=vec(16,i=>{
    const p=i?pow(xi,i-1):0n,l=1n^pow(2n^p,15);
    return [mul(l,1n^xi),mul(l,xi)];
  }).flat();
  const span=new Map();
  function reduce(z,w=0n,insert=false){
    while(z){
      const p=z&-z,e=span.get(p);
      if(!e){
        check(insert,'span');
        span.set(p,[z,w]);return 0n;
      }
      z^=e[0];w^=e[1];
    }
    return w;
  }
  for(let i=0;i<32;i++)for(let j=0;j<32;j++)
    check(reduce(mul(enc[i],enc[j]),i===j?1n<<BigInt(i):0n,true)===0n,'basis pair');
  for(let i=0n;i<128n;i++)reduce(1n<<i,0n,true);
  const lift=enc.map(v=>mul(v,v));
  const pivots=new Map();
  function insert(z){
    while(z){
      const p=z&-z;
      if(!pivots.has(p)){pivots.set(p,z);return true;}
      z^=pivots.get(p);
    }
    return false;
  }
  for(const x of lift)check(insert(x),'right inverse');
  for(let k=0n;k<128n;k++){
    let z=1n<<k;
    const w=reduce(z);
    for(let j=0;j<32;j++)if((w>>BigInt(j))&1n)z^=lift[j];
    if(insert(z))lift.push(z);
  }
  check(lift.length===128,'mask rank');
  lift.forEach((x,i)=>check(reduce(x)===(i<32?1n<<BigInt(i):0n),'decode lift'));
  return {enc,lift,decode:x=>reduce(x)};
}
async function bitProducts(d,pool,code,name,bank,links){
  const h=Math.ceil(links.length/32);
  const pack=side=>vec(h,i=>{
    const group=links.slice(32*i,32*i+32);
    return weighted(group.map(p=>bank[p[side]]),code.enc);
  });
  const z=await pool.multiply(name,pack(0),pack(1));
  const bits=d.bits(128*h);
  const masked=z.map((w,i)=>d.join(plus(w,weighted(bits.slice(i*128,i*128+128),code.lift))));
  const open=await opening(d.io,d.key,'old/'+name+'/decode',masked,true);
  const out=[];
  for(let i=0;i<h;i++){
    const x=code.decode(open[i]);
    for(let j=0;j<32&&out.length<links.length;j++){
      const r=bits[i*128+j];
      out.push(plus(r,pair(d.constant('A',(x>>BigInt(j))&1n))));
    }
  }
  bank.push(...out);
}
module.exports={supply,embedding,bitProducts};
