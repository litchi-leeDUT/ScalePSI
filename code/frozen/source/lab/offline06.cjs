'use strict';
const assert=require('node:assert/strict');
const {vec}=require('../base/lab/field02.cjs');
const {layout}=require('../base/lab/protocol05.cjs');
const {bank,byteCode,trees}=require('../base/lab/ports09.cjs');
const {domain,transfer,linear}=require('../base/lab/lines06.cjs');
const {embedding}=require('../base/lab/supply06.cjs');
const {shape,convert}=require('./columns03.cjs');
const {session,describe}=require('./backend05.cjs');
const {lift}=require('./bits04.cjs');
const {rot16}=require('./rot06.cjs');
const {supply,decodeProducts,route}=require('./supply06.cjs');
const {restrict,tail,hashLines}=require('./narrow06.cjs');
const roles=['A','B'];
function plan(n,network=false){
  const items=[],spaces=[];
  function add(name,count){
    items.push({name,sender:describe(name).V,count});
  }
  function group(id,m){
    add(id+'/rot',248*m);add(id+'/alpha',m);add(id+'/beta',2*m);
  }
  function narrow(H,kind,n){
    spaces.push({id:'old',H,kind,n});return n+tail;
  }
  if(network){
    assert(n===32);
    const L=11,h=n*L/32;
    group('old',h);
    add('old/A/field',4*h+h+L+(n+1)*(L-1)+narrow('A','kernel',h)+narrow('A','upper',n));
    add('old/B/field',3*h+narrow('B','kernel',h)+narrow('B','upper',n));
    for(const H of roles)add('old/'+H+'/bit',2*n+32*h+18*n+(H==='A'?L*n:0));
    return {items,spaces,h};
  }
  assert(Number.isInteger(n)&&n>0&&n<=16);
  const h=Math.ceil(189*n/32)+Math.ceil(62*n/32),p=shape([n],n);
  add('tree0',248*n);group('old',2*h);
  for(const H of roles){
    const restricted=narrow(H,'input',n)+narrow(H,'kernel',h);
    add('old/'+H+'/field',(H==='A'?9:7)*h+3+(H==='B'?n:0)+restricted);
    add('old/'+H+'/bit',194*n+32*h);
  }
  group('new',n);
  add('new/A/field',5*n+2);add('new/A/bit',128*n);
  add('new/B/field',3*n+1);add('new/B/bit',n);
  for(const H of roles)add('main/'+H,p.count[H]);
  return {items,spaces,h};
}
async function prepare(io,key,omega,plan,g,rg,batch,mainBank){
  const take=batch?null:session(io,key,omega,{g}),raw={},local={},main={},restricted={};
  const all=batch?await batch(io,key,omega,plan.items,rg):null;
  const code=embedding(),C=byteCode();
  for(const {name,count,sender} of plan.items){
    assert.equal(describe(name).V,sender);
    if(mainBank&&name.startsWith('main/'))continue;
    const b=all?all[name]:name.endsWith('/rot')?await rot16(io,name,count,rg):await take(name,count);
    const [id,H,type]=name.split('/');
    if(id==='main')main[H]=bank(b.rows);
    else if(type)local[name]=bank(b.rows);
    else raw[name]=b;
  }
  for(const spec of plan.spaces){
    const {id,H,n,kind}=spec;
    assert.equal(id,'old');
    const rows=local[id+'/'+H+'/field'].take(n+tail);
    (restricted[kind]??={})[H]=bank(await restrict(io,key,spec,rows,code));
  }
  const ports={
    lines(id,H,space,m){
      if(space==='key127'){
        if(id==='old')return restricted.input[H].take(m);
        assert(H==='A'&&id==='new');
        return vec(m,()=>lift(local['new/A/bit'].take(127)));
      }
      return local[id+'/'+H+'/'+space].take(m);
    },
    port(label){
      assert(Object.hasOwn(raw,label),'spent port');
      const p=raw[label];delete raw[label];return p;
    },
    exhaust(){
      assert(!Object.keys(raw).length);
      for(const b of Object.values(local))b.exhaust();
      for(const row of Object.values(restricted))for(const pool of Object.values(row))pool.exhaust();
    }
  };
  const table=mainBank??{ports:{lines(id,H,space,m){
    assert(id==='old'&&space==='field');return main[H].take(m);
  }},exhaust(){main.A.exhaust();main.B.exhaust();}};
  if(mainBank)await mainBank.confirm(io);
  else await io.agree('ports');
  io.advance('preprocess');
  return {old:domain(io,ports,'old',key),next:domain(io,ports,'new',omega),
    table,ports,kernels:restricted.kernel,upper:restricted.upper,C,code};
}

async function offline(io,n,key,omega,g=2,rg=1,batch,mainBank){
  const spec=plan(n),params=shape([n],n,'flat',g);
  const {old,next,table,ports,kernels,C,code}=await prepare(io,key,omega,spec,g,rg,batch,mainBank);
  const circuit=layout(n),pool=await supply(old,C,ports,2*spec.h),gates=old.bits(193*n);
  for(const [tag,links] of [['pair',circuit.pairs],['triple',circuit.triples]]){
    const side=j=>links.map(p=>gates[p[j]]);
    gates.push(...await decodeProducts(old,pool,code,kernels,tag,side(0),side(1)));
  }
  pool.exhaust();
  const gate=gates.map(old.join),unit=vec(128,j=>1n<<BigInt(j));
  const entry=vec(n,i=>linear(gate.slice(193*i,193*i+128),unit));
  const q=old.lines('A',n,'key127'),bits=old.bits(n);
  const {x,y}=await transfer(old,next,q,bits);
  const output=await supply(next,C,ports,n);
  const product=await output.multiply('product',x,y,'A');
  output.exhaust();
  const {left:a,right:b,shares:s}=await trees(io,C,n,ports.port('tree0'));
  const [{p,prod,B}]=await convert(io,key,[{a,b,s}],params,table);
  const yPad=old.lines('B',n,'key127').map(old.own),h=old.lines('B',n).map(old.own);
  ports.exhaust();
  return {p,prod,B,xPad:q.map(old.own),yPad,h,gate,oldBit:bits.map(old.join),
    outQ:x.map(next.join),outBit:y.map(next.join),outProduct:product.map(next.join),entry,circuit};
}

// Independent two-ended route and candidate projection diagnostic.
async function network(io,key,controls){
  io.advance('correlation');
  const n=32,spec=plan(n,true);
  const {old,ports,kernels,upper,C,code}=await prepare(io,key,0n,spec,2,1);
  const pool=await supply(old,C,ports,spec.h);
  const hashes={};
  for(const H of roles)hashes[H]=upper[H].take(n).map(x=>hashLines(x,old.lines(H,18,'bit')));
  const bits=old.bits(2*n);
  const {work,idx}=await route(old,pool,code,kernels,bits,controls);
  pool.exhaust();ports.exhaust();await io.agree('prepared');
  return {hashes,input:bits.map(old.join),output:work.map(old.join),idx};
}
module.exports={offline,plan,network};
