'use strict';
// Counting from the circuit. No round 09 totals as inputs.
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {generatePlan}=require('../lab/plan09.cjs');
const {generation,after}=require('./wire09.cjs');
const {error}=require('./filter09.cjs');
const n=65536,N=66048,D=229,K=1024,depth=2*Math.log2(n*2)-1;
const target=1100000*(4074+129),reserve=65536,cap=2**23,max=2**22;
const roles=['A','B'],sum=a=>a.reduce((s,v)=>s+v,0),ceil=Math.ceil;
const batches=[43,14,5,2,1],tri=[42,14,5,1,0];
const gates=batches.map((z,i)=>(z+3*tri[i])*N/32);
const G=sum(gates),R=depth*n/32,P=G+R,M=2*G+R,J=N/512*(batches.length+tri.filter(Boolean).length);
function demand(){
  const items=[],spaces=[],rows={A:0,B:0};
  const add=(name,H,count)=>items.push({name,count,sender:H==='A'?'B':'A'});
  for(let i=0;i<K;i++){
    const c=i<512?65:64,h=c+1;
    rows.A+=D+c*D+h*D+c+1; // guard, all powers, S, inverse, proof mask
    rows.B+=D+h*D+Number(i===0);
  }
  for(const H of roles)add('main/'+H,H,rows[H]);
  const aux=(id,m,output)=>{
    for(const H of roles){
      const A=H==='A',local=output?(A?n+1:0):G+J+(A?R+depth:0);
      const index=output||!A?0:(depth-1)*(n+1);
      const copy=1+(output&&A?n:0);
      const proof=output?0:A?N+2+7*N/32+66:n+2+(5*n+K)/32+33;
      const restricted=output?0:n+(A?N:n)+P+3*128;
      add(id+'/'+H+'/field',H,(A?4:3)*m+local+index+copy+proof+restricted);
      add(id+(A?'/beta':'/alpha'),H,(A?2:1)*m);
    }
  };
  aux('old',M,false);aux('new',n,true);
  for(const [id,m] of [['old',M],['new',n]]){
    for(const H of roles){
      const A=H==='A';
      const bits=(128+sum(batches))*N+32*P+18*(A?N:n)+(A?depth*n+N:0);
      add(id+'/'+H+'/bit',H,n+(id==='old'?bits:0));
    }
    add(id+'/rot','B',31*8*m);
  }
  for(let i=0;i<K;i++)add('tree'+i,'B',31*8*D);
  for(const H of roles)for(const [kind,z] of [['input',n],['upper',H==='A'?N:n],['kernel',P]])
    spaces.push({id:'old',H,kind,n:z});
  return {items,spaces};
}
// Rebuild conversion records as a multiset, by role, size and tag.
// Order and stopped-prefix handling are separate obligations.
function tail(){
  const c={A:0,B:0,headers:0,frames:0,logical:0},parts={};
  let pool='aux',scope='aux';
  function add(tag,r,size,count=1){
    assert(Number.isSafeInteger(size)&&size>0);
    const role=roles[r],key=scope+'/'+tag;
    c[role]+=size*count;c.logical+=count;
    parts[pool]=(parts[pool]||0)+size*count;
    for(let i=0;i*max<size;i++){
      c.frames+=count;c.headers+=count*(16+Buffer.byteLength(key+'/'+i));
    }
  }
  const both=(tag,z,k)=>roles.forEach((_,r)=>add(tag,r,z,k));
  const seal=k=>{both('MAC.digest',32,k);both('MAC.salt',32,k);};
  const coin=tag=>{both(tag+'.commit',32);both(tag+'.open',32);};
  function batch(h,one,decode,k){
    for(let r=0;r<2-Number(one);r++){
      add('mullocal',r,16*h,k);add('mul.rho',1-r,16,k);add('mul.response',r,32,k);
    }
    add('muldx',0,(one?16:32)*h,k);add('muldy',1,(one?16:32)*h,k);seal(k);
    if(decode){both('decode',16*h,k);seal(k);}
  }
  for(const m of [M,n]){
    pool='rot';add('choice',1,15*m);add('adjust',0,464*m);pool='aux';
    add('blindB',1,16*m);add('blindA',0,32*m);
    for(const tag of ['shiftA','shiftB','mulcoin'])coin(tag);
    for(const tag of ['mula','muls'])add(tag,0,32*m);
    add('mult',1,32*m);add('mulb',1,16*m);add('multopen',0,16*m);seal(1);
  }
  batches.forEach((x,i)=>{
    batch((x+2*tri[i])*16,false,true,N/512);
    if(tri[i])batch(tri[i]*16,false,true,N/512);
  });
  batch(n/32,true,true,depth);add('controls',0,n/8,depth);
  add('indices',0,16*n,depth-1);add('indices.rho',1,16,depth-1);add('indices.response',0,32,depth-1);
  add('exportQ',0,16*n);both('exportBit',n/8);both('exportHide',16);
  coin('export');both('exportOpen',16);seal(2);batch(n,true,false,1);
  const trees={paths:31*112*K*D,swaps:15*K*D,align:15*(N+2*K)*D};
  for(let i=0;i<K;i++){
    const z=64+Number(i<512),L=(z+1)*D;
    scope='main'+i;pool='bucketTrees';add('swap',1,15*D);add('tree',0,(31*112+15*(z+2))*D);
    pool='main';add('b',1,16*D);if(!i)add('keyShare',1,16);
    coin('left');coin('right');coin('raw');
    add('leftSeal',0,32);add('leftSalt',0,32);add('t0',1,16*L);
    add('guardA',0,16*D);add('representatives',0,16*z*D);add('correction',0,16*z*(D-1));
    add('s',0,16*L);add('inverse',0,16*z);add('maskedFold',0,16*D);seal(1);
    add('powers.fold',1,16);add('powers.response',0,32);
  }
  assert.equal(sum(Object.values(trees)),parts.bucketTrees);
  const v=after(),p=v.conversion;
  for(const k in parts)assert.equal(parts[k],v.parts[k].total);
  assert.deepEqual(c,{A:p.payload.A,B:p.payload.B,logical:p.logical,frames:p.frames-2,
    headers:p.headers-2*(16+'prepared/0'.length)});
  const rec=require('../base/lab/wire04.cjs').schedule(true,'online10',true).frames;
  const online=sum(rec.map(f=>f.bytes)),head=sum(rec.map(f=>16+('online/'+f.tag+'/0').length))+2*(16+'deliver/0'.length);
  assert.equal(online,v.online.payload.total);assert.equal(head,v.online.headers);
  assert(64+head<=reserve);
  return {trees,parts,conversion:c.A+c.B,online,conversionFrames:p.frames,conversionExtra:p.extra,
    onlineFrames:rec.length+2,onlineExtra:64+head,unused:reserve-head-64};
}
function quote(single,t,post){
  const {items,spaces}=demand(),plan=generatePlan(items,spaces,t,{single});
  const wire=generation(plan),expected=[],banks={A:{},B:{}},work={A:0,B:0};
  const groups={},counts={};
  let main=0,other=0,extra=0,frames=0,blocks=0,windows=1,peakPath=0;
  for(const {name,count,sender} of items){
    const rot=name.endsWith('/rot'),tree=name.startsWith('tree'),auth=name.startsWith('main/');
    const field=!(tree||rot||name.endsWith('/bit')),g=/^new\/[AB]\//.test(name)?2:1;
    const step=field?(g===1?single:50000):520000;
    const category=auth?'main':tree?'tree':rot?'rot':field?'auxField':'auxBit';
    const p=groups[category]??={rows:0,blocks:0,body:0,extra:0};
    p.rows+=count;
    for(let rest=count;rest>0;rest-=step){
      const z=Math.min(rest,step),a=field?16*z:ceil(z/8);
      const used=roles.map(r=>16*z+(sender===r?0:a));
      if(roles.some((r,i)=>work[r]+used[i]>cap)){windows++;work.A=work.B=0;}
      for(const [i,r] of roles.entries()){
        work[r]+=used[i];assert(work[r]<=cap);
        const v=rot?(sender===r?4:3)*z:used[i];
        banks[r][category]=(banks[r][category]??0)+v;
      }
      expected.push([name,z,g,windows]);
      const m=(field?248:128)*g;
      const path=field?3472*g:16*(128-t)*g;
      const align=field?(31*g-16)*(z+65):(t*g-1)*(a+40);
      peakPath=Math.max(peakPath,path+align);assert(peakPath<=max);
      const body=16*(m+128)+path+(field?15*g*z:0);
      const audit=align-(field?15*g*z:0)+(field?1935*g+64*(16+31*g):24*(1+m))+96+16*g;
      p.blocks++;p.body+=body;p.extra+=audit;
      if(auth)main+=body;else other+=body;
      extra+=audit;blocks++;frames+=field?28:27;
      const type=(rot?'rot':field?'field':'bit')+g;
      counts[type]=(counts[type]??0)+1;
    }
  }
  assert.deepEqual(plan.ws.flatMap((w,j)=>w.map(b=>[b.name,b.n,b.g,j+1])),expected);
  const restricted=sum(spaces.map(s=>ceil(({input:1,upper:18,kernel:32})[s.kind]*(s.n+128)/8)+32+4096));
  extra+=restricted+96*windows;frames+=3*spaces.length+3*windows+2;
  const gen=main+other+extra,calls=2*blocks*10624,headers=12*frames,ports=64;
  const genWire=gen+calls+headers+ports;
  assert.deepEqual([main,other,extra,calls,genWire,frames],
    [plan.bill.main,plan.bill.other,plan.bill.extra,plan.bill.calls,wire.wire,wire.frames]);
  const cold=gen+post.conversion+post.online+reserve,setup=276;
  const fixed=cold+calls+headers+ports+setup+post.conversionExtra;
  const totalFrames=frames+4+post.conversionFrames+post.onlineFrames;
  const e=error(plan);
  assert.deepEqual(e.counts,counts);
  const room=target-fixed;
  return {single,t,main,other,extra,gen,cold,fixed,room,layoutBytes:fixed-post.unused,
    setup,calls,headers,ports,genWire,frames,totalFrames,blocks,windows,peakPath,counts,groups,restricted,
    banks,encoded:roles.map(r=>sum(Object.values(banks[r]))),baseline:ceil(fixed*10/11),wire,
    allowancePerFrame:Math.floor(room/totalFrames),allowancePerExtension:Math.floor(room/(blocks*2)),
    error:e};
}

function history(){
  const get=i=>require('./budget0'+i+'.json');
  const a=get(1).scenarios;
  return [a.dense,a.internal,get(2).shared,get(3).cases.find(x=>x.name==='flat2'),
    get(4).cases.find(x=>x.mode==='flat'&&x.g===2&&x.limit===655360),
    get(5).cases[0],get(6).cases.at(-1),get(7).rows.at(-1),get(8).rows.at(-1),get(9).wide]
    .map((x,i)=>{
      const v=k=>x[k]?.total??x[k];
      const row={main:v('main'),other:v('other'),extra:v('adjust')??x.extra??0,
        conversion:v('conversion'),online:v('online'),reserve:x.reserve,cold:x.cold};
      assert.equal(row.main+row.other+row.extra+row.conversion+row.online+row.reserve,row.cold);
      assert.equal(row.online,14866896);assert.equal(row.reserve,reserve);
      if(i){
        const report=fs.readFileSync(path.join(__dirname,'../reports/0'+i+'.md'),'utf8').replaceAll(',','');
        assert(report.includes(String(i===9?x.fixed:x.cold)));
      }
      return row;
    });
}
function build(){
  const post=tail(),old=quote(50000,10,post),best=quote(262144,10,post),historyRows=history();
  const previous=require('./budget09.json').wide;
  for(const k of ['main','other','extra','gen','fixed','cold','room','blocks','windows','wire'])
    assert.deepEqual(old[k],previous[k],k);
  const tests=[12,13,14].map(t=>{
    const {fixed,room}=quote(262144,t,post);return {t,fixed,room};
  });
  const dense=historyRows[0];
  const delta={main:dense.main-best.main,gen:dense.main+dense.other-best.gen,
    conversion:post.conversion-dense.conversion,cold:dense.cold-best.cold,
    saving09:old.fixed-best.fixed};
  assert.equal(delta.saving09,37102*(old.blocks-best.blocks)+132*(old.windows-best.windows));
  return JSON.parse(JSON.stringify({scope:'conditional, successful application layout, not a deployment bound',
    target,reserve,historyRows,post,old,best,tests,delta},(_,x)=>typeof x==='bigint'?String(x):x));
}
module.exports={build,demand,tail,quote};
if(require.main===module){
  const data=build(),f=path.join(__dirname,'budget10.json'),opt=process.argv[2];
  assert([undefined,'--check','--record'].includes(opt));
  if(opt==='--check')assert.deepEqual(data,JSON.parse(fs.readFileSync(f,'utf8')));
  if(opt==='--record')fs.writeFileSync(f,JSON.stringify(data,null,2)+'\n',{flag:'wx'});
  console.table([data.old,...data.tests,data.best].map(({single=262144,t,fixed,room})=>({single,t,fixed,room})));
}
