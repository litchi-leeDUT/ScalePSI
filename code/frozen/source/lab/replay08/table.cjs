'use strict';
// Main-table diagnostic only. The parent gets synthetic internal projections
// after both checks, never during generation. No output-domain PSI delivery.
const assert=require('node:assert/strict');
const {randomBytes}=require('node:crypto');
const {vec,mul,encode,decode}=require('../../base/lab/field02.cjs');
const {bank,byteCode}=require('../../base/lab/ports09.cjs');
const {extend,correlated}=require('../../base/lab/ot09.cjs');
const {shape,convert}=require('../columns03.cjs');
const {scoped}=require('../vole02.cjs');
const {staged}=require('./stage.cjs');
const {trees}=require('./trees.cjs');
const D=229;
const basis=[vec(128,i=>1n<<BigInt(i))];
const orbit={
  orbits(d){
    assert(Number.isInteger(d)&&d>=1&&d<=256);
    const out=[];
    for(let j=1;j<=d;j+=2){
      const chain=[];
      for(let t=j;t<=d;t*=2)chain.push(t);
      out.push(chain);
    }
    return out;
  },
  expand(rows,h,holder){
    assert(rows.length===128&&h>0&&h<=9);
    while(basis.length<h)basis.push(basis.at(-1).map(x=>mul(x,x)));
    const v=rows.reduceRight((a,w)=>{
      assert(w.v===0n||holder&&w.v===1n);
      return (a<<1n)|w.v;
    },0n);
    return {v,t:vec(h,j=>rows.reduce((a,w,i)=>a^mul(basis[j][i],w.t),0n))};
  }
};
async function legacy(io,key,count){
  // 2048 field lines per call so that even the correction fits SP05's
  // 4 MiB frame. Each call has its own prefix, OT points, tail and check.
  async function make(label,V,n,width,delta){
    const rows=[],step=262144/width;
    for(let j=0;j*step<n;j++){
      const sub=scoped(io,'8/'+label+'/'+j);
      sub.fold09=io.fold09;
      const part=Math.min(n-j*step,step);
      const pool=await extend(sub,V,part*width);
      const r=await correlated(sub,pool,V,label,part,width,delta);
      pool.exhaust();
      for(const w of r)rows.push(w);
    }
    return rows;
  }
  const mine=v=>v===io.role?key:undefined;
  const delta=io.role==='A'?decode(randomBytes(16),1)[0]:undefined;
  return {tree0:{rows:await make('tree0','A',248*D,1,delta),delta},
    'main/A':{rows:await make('main/A','B',count.A,128,mine('B'))},
    'main/B':{rows:await make('main/B','A',count.B,128,mine('A'))},
    orbit:{rows:await make('orbit','B',count.bits,1,mine('B'))}};
}
async function run(io,mode,c,issue=staged){
  assert([1,64,65].includes(c)&&['batch1','dense'].includes(mode));
  io.advance('correlation');
  const [key,omega]=decode(randomBytes(32),2);
  const dense=mode==='dense',params=shape([c],D,dense?'orbit':'flat',2,orbit);
  const {count}=params;
  const raw=dense?await legacy(io,key,count):await issue(io,key,omega,[
    {name:'tree0',count:248*D,sender:'A'},
    {name:'main/A',count:count.A,sender:'B'},
    {name:'main/B',count:count.B,sender:'A'}
  ],1);
  const a=bank(raw['main/A'].rows),b=bank(raw['main/B'].rows);
  const bits=dense?bank(raw.orbit.rows):null;
  const pools={orbit,nextOrbit:()=>bits.take(128),ports:{lines(id,H,space,m){
    assert(id==='old'&&space==='field'&&['A','B'].includes(H));
    return (H==='A'?a:b).take(m);
  }},exhaust(){a.exhaust();b.exhaust();bits?.exhaust();}};
  await io.agree('ports');io.advance('preprocess');
  const {left,right,shares}=await trees(io,byteCode(),D,raw.tree0,c);
  const [out]=await convert(io,key,[{a:left,b:right,s:shares}],params,pools);
  await io.agree('prepared');await io.finish();
  const fields=[key];
  for(const name of ['R','x','B','p','prod'])for(const w of out[name])fields.push(w.v,w.t);
  return encode(fields);
}
function verdict(c){
  const L=D*(c+1),m=D*c;
  return {before:L,after:L,maskTags:D,powers:m,products:m,sharedTags:2*m+D,
    toChecker:32*(1+2*(2*L+D+2*m))};
}
function inspect(c,A,B){
  assert([1,64,65].includes(c));
  const v=verdict(c);
  const read=buf=>{
    const a=decode(buf,v.toChecker/32);
    let at=1;
    const take=n=>vec(n,()=>({v:a[at++],t:a[at++]}));
    const x={key:a[0],R:take(v.before),x:take(v.after),B:take(D),p:take(v.powers),prod:take(v.products)};
    assert.equal(at,a.length);return x;
  };
  const a=read(A),b=read(B),k=a.key^b.key;
  for(const name of ['R','x'])for(const [i,w] of a[name].entries()){
    const y=b[name][i];
    assert(y.v===0n&&(w.t^y.t)===mul(b.key,w.v),'local projection');
  }
  const check=(name,i)=>{
    const l=a[name][i],r=b[name][i],z=l.v^r.v;
    assert((l.t^r.t)===mul(k,z),'combined tag');
    return z;
  };
  const masks=vec(D,j=>check('B',j));
  for(let i=0;i<c;i++){
    const root=a.x[i+1].v;
    assert(root!==0n);
    let z=1n;
    for(let j=0;j<D;j++){
      z=mul(z,root);
      assert(check('p',i*D+j)===z,'power');
      assert(check('prod',i*D+j)===mul(masks[j],z),'product');
    }
  }
  return v;
}
module.exports={orbit,run,inspect,verdict};
