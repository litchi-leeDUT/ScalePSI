'use strict';
const assert=require('node:assert/strict');
const path=require('node:path'),fs=require('node:fs');
const prev=require('./backend05.cjs');
const {header}=require('../base/lab/channel05.cjs');
const {describe}=require('../lab/backend05.cjs');
const {layout,tail}=require('../lab/narrow06.cjs');
const roles=['A','B'],amount=(A=0,B=0)=>({A,B,total:A+B});
const sum=(xs,f=x=>x)=>xs.reduce((r,x)=>r+f(x),0);
const plus=(...xs)=>amount(...roles.map(p=>sum(xs,x=>x[p])));
const debit=(x,y)=>amount(x.A-y.A,x.B-y.B);
const tally=(frames,f)=>amount(...roles.map(p=>sum(frames.filter(x=>x.role===p),f)));

// Reuse the actual block format with a separate ROT namespace. Identical
// tag lengths. Check the resulting lengths, directions and cost independently.
function price(req,g,rg,frames,limit=655360){
  const {name,sender,count}=req;
  assert.equal(describe(name).V,sender);
  if(!name.endsWith('/rot'))return prev.quote(req,g,{},frames);
  assert([1,2,3].includes(rg)&&Number.isSafeInteger(count)&&count>0&&
    Number.isSafeInteger(limit)&&limit>0&&limit<=655360);
  const parts=[];
  for(let j=0;j*limit<count;j++){
    const n=Math.min(limit,count-j*limit),x=prev.block(name,j,n,'A',true,rg);
    const f=x.out.map(t=>({...t,tag:t.tag.replace('v2/5/','v2/6/').replace('b4/old/','b4/rot/')}));
    assert.deepEqual(tally(f,t=>header(1,t.role,0,t.tag,t.len).length),x.headers);
    const T=16*rg;
    assert.deepEqual(x.gen,amount(128*T,2048+112*T));
    assert.deepEqual(x.check,amount(48+16*rg,(T-1)*(Math.ceil(n/8)+40)+24*(1+8*T)+48));
    assert.deepEqual(x.refresh,amount(64,32));
    if(frames)frames.push(...f);
    parts.push({...x,b:1,frames:f.length});
  }
  return {name,count,H:'B',...prev.merge(parts)};
}
function surcharge(spaces,frames){
  const z=spaces.flatMap(layout);
  if(frames)frames.push(...z);
  const check=tally(z,x=>x.len);
  const headers=tally(z,x=>header(1,x.role,0,x.tag,x.len).length);
  return {gen:amount(),calls:amount(),refresh:amount(),check,payload:check,headers,
    wire:plus(check,headers),b:0,frames:z.length};
}
function bound(g,rg,f,b,r,u){
  // 05: ordinary fields and bits. ROT: same two-group bound or
  // a fresh unexported, filtered difference per block. Count branch once.
  const a=prev.errors(g,f,b+(rg===g?r:0),r);
  const den=1n<<512n,G=1n<<40n,q=1n<<128n;
  let num=['fieldNum','bitNum','branchNum','refreshNum'].reduce((s,k)=>s+BigInt(a[k]),0n);
  let single=0n;
  if(rg===1){
    const J=1n+128n*32640n;
    single=BigInt(r)*(J**2n*(den>>192n)+(3n*G+5n)*(den/q)+
      (4n*G+4n+8n*(G+2n)**2n)*(den/(q*q)));
  }else assert.equal(rg,g);
  const restricted=BigInt(u)*(2n*(den/q)+(G+1n)*(den/(q*q)));
  num+=single+restricted;
  return {base:a,rotSingleNum:String(single),restrictedNum:String(restricted),num:String(num),
    upperTimes1e32:String((num*10n**32n+den-1n)/den)};
}
function build(){
  const p=prev.build(),old=p.cases[0],{n,N,K,P}=p.shape;
  const stages=2*Math.log2(2*n)-1,R=n*stages/32;
  assert.equal(P,251*N/32+R);
  const trees=prev.merge(Array.from({length:K},(_,i)=>prev.quote({...p.tree,name:'tree'+i},2)));
  function row(name,rg,sparse,narrow){
    const g=2,requests=structuredClone(p.requests),spaces=[];
    const get=id=>requests.find(x=>x.name===id);
    const m0=2*P-(sparse?R:0),m1=(sparse?1:2)*n,m=m0+m1,removed=2*(P+n)-m;
    for(const [id,z] of [['old',m0],['new',m1]]){
      const before=get(id+'/alpha').count,d=before-z;
      assert.equal(get(id+'/rot').count,744*before);
      assert.equal(get(id+'/beta').count,2*before);
      get(id+'/alpha').count=z;get(id+'/beta').count=2*z;
      get(id+'/rot').count=248*z;
      const oldKey=id==='old';
      get(id+'/A/field').count-=4*d+(sparse&&oldKey?n+1:0);
      get(id+'/B/field').count-=3*d+d+(sparse?(oldKey?stages:1):0);
    }
    if(narrow)for(const H of roles){
      for(const [kind,count,drop] of [['input',n,127],['upper',H==='A'?N:n,110],['kernel',P,96]]){
        spaces.push({id:'old',H,kind,n:count});
        get('old/'+H+'/bit').count-=count*drop;
        get('old/'+H+'/field').count+=count+tail;
      }
    }
    const priced=requests.map(r=>price(r,g,rg));
    const group=re=>prev.merge(priced.filter(x=>re.test(x.name)));
    const groups={table:group(/^main/),fields:group(/\/field$/),long:group(/\/(alpha|beta)$/),
      bits:group(/\/bit$/),rot:group(/\/rot$/),trees,restrictions:surcharge(spaces)};
    const all=prev.merge(Object.values(groups)),main=groups.table.gen;
    const other=debit(all.gen,main),adjust=plus(all.check,all.refresh);
    // Separate actual ROT messages from per-column and per-local terms.
    const dropROT=amount(154*2*(P+n),77*2*(P+n)),newROT=amount(464*m,15*m);
    const dropSupply=amount(128*removed,80*removed);
    const dropLocal=sparse?amount(16*(stages+1),16*removed+32*(stages+1)):amount();
    const dropIndex=sparse?amount(16*n+32,16):amount();
    const edits={dropROT,newROT,dropSupply,dropLocal,dropIndex};
    const conversion=debit(plus(old.conversion,newROT),plus(dropROT,dropSupply,dropLocal,dropIndex));
    const {online,reserve,setup,sync}=old,body=plus(main,other,adjust,conversion,online);
    const cold=body.total+reserve,withCalls=cold+all.calls.total,framed=withCalls+all.headers.total+setup+sync;
    assert.equal(framed,all.wire.total+conversion.total+online.total+reserve+setup+sync);
    assert.deepEqual(groups.table,old.groups.table);assert.deepEqual(trees,old.groups.trees);
    const f=groups.table.b+groups.fields.b+groups.long.b,b=groups.bits.b+groups.trees.b;
    const local=bound(g,rg,f,b,groups.rot.b,spaces.length);
    assert.equal(all.b,f+b+groups.rot.b);
    return {name,g,rg,sparse,narrow,m0,m1,removed,requests,spaces,edits,groups,
      main,other,adjust,conversion,online,reserve,body,cold,calls:all.calls,extensions:2*all.b,
      withCalls,frames:all.frames,generationHeaders:all.headers,setup,sync,framed,
      saved05:old.cold-cold,saved35:p.v35-cold,overTarget:cold-p.target,local};
  }
  const cases=[row('wide2',2,false,false),row('wide1',1,false,false),row('owner',1,true,false),
    row('joint2',2,true,true),row('joint1',1,true,true)];
  const best=cases.at(-1);
  const inventory=p.requests.map((x,i)=>{
    const y=best.requests[i],s=describe(y.name);
    assert.equal(x.name,y.name);assert.equal(x.sender,y.sender);
    return {pool:y.name,holder:s.H,V:s.V,scalar:s.scalar,old:x.count,next:y.count};
  });
  inventory.push({pool:'trees',holder:'B',V:'A',scalar:'bucket',old:p.tree.count*K,next:p.tree.count*K});
  return {scope:'conditional, full domain, primary layout only. No physical run.',shape:{...p.shape,stages,R},
    target:p.target,v35:p.v35,previous:old,inventory,cases,unknown:p.unknown};
}
module.exports={build,price,surcharge,bound};
if(require.main===module){
  const arg=process.argv[2],data=build(),file=path.join(__dirname,'budget06.json');
  assert([undefined,'--write','--check'].includes(arg));
  if(arg==='--write')fs.writeFileSync(file,JSON.stringify(data,null,2)+'\n');
  if(arg==='--check')assert.deepEqual(JSON.parse(fs.readFileSync(file,'utf8')),data);
  console.table(data.cases.map(x=>({name:x.name,main:x.main.total,other:x.other.total,adj:x.adjust.total,
    conv:x.conversion.total,cold:x.cold,withCalls:x.withCalls,framed:x.framed,local:x.local.upperTimes1e32})));
}
