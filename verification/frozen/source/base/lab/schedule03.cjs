'use strict';
// Protocol events, not packets. No measurement files or wall-clock estimates.
const assert=require('node:assert/strict');
const {fixtures,verify}=require('./ledger.cjs');
const n=65536,N=66048,K=1024,D=229,chunk=512;
const main=['trees','b/key','project','seal','shift','t0','open','s/inverse','lambda','z','guard','power'];
const group=['rot','blindB','v','blindA','u','bind4','lambda','z','guard'];
const transfer=['copies','hide','eta','open','oldCheck','newCheck'];
const cap=i=>i<512?65:64;
const seq=n=>Array.from({length:n},(_,i)=>i);
function sizes(full) {
  const counts=full?[43,14,5,2,1]:[32,16,8,4,2,1];
  const tri=full?[42,14,5,1,0]:counts.map(()=>0);
  const list=[];
  function append(id,bits){assert.equal(bits%32,0);list.push({id,h:bits/32});}
  for(const b of seq(N/chunk))for(const j of seq(counts.length)){
    append('pair/'+b+'/'+j,chunk*(counts[j]+2*tri[j]));
    if(tri[j])append('triple/'+b+'/'+j,chunk*tri[j]);
  }
  const depth=2*Math.log2(2*n)-1;
  for(const i of seq(depth))append('route/'+i,n);
  const slots=list.reduce((s,x)=>s+x.h,0);
  return {groups:[list,[{id:'output',h:n}]],columns:[2*slots,2*n],
    depth,layers:counts.length};
}
function trace(full) {
  const {groups,columns,depth}=sizes(full),events=[];
  for(let g=0;g<2;g++){
    const domain=g?'output':'internal';
    if(g)for(const stage of transfer)events.push({kind:'transfer',stage});
    for(const stage of group)events.push({kind:'supply',domain,stage,m:columns[g],
      alpha:domain+'/alpha',beta:domain+'/beta'});
    let start=0;
    for(const {id,h} of groups[g]){
      events.push({kind:'batch',domain,id,h,start,decode:g===0});
      start+=2*h;
    }
    if(!g)for(const i of seq(depth).reverse())events.push({kind:'index',i});
    events.push({kind:'exhaust',domain,start});
  }
  for(const [a,b] of [[0,2],[2,4],[4,6],[6,main.length]])for(const i of seq(K))
    for(const stage of main.slice(a,b))
      events.push({kind:'main',stage,i,h:cap(i)+1,delta:'delta/'+i,key:'internal/B',D});
  events.push({kind:'ready'});
  return events;
}
function validate(events,full) {
  const {groups,columns,depth,layers}=sizes(full);
  const family=new Set(['internal/A','internal/B','output/A','output/B']),state=seq(K).map(()=>0);
  let pos=0,F=0,J=0,decodes=0,auxTwice=0,treeBytes=0,retained=0,raw=0;
  let powers=0,index=0,locals=0,oldLayers=0,newLayers=0;
  function take(kind) {
    const event=events[pos++];
    assert.equal(event?.kind,kind,'stage '+kind);
    return event;
  }
  function allocate(token){
    assert(typeof token==='string' && token.length>0);
    assert(!family.has(token),'reused scalar handle');family.add(token);
  }
  for(let g=0;g<2;g++){
    if(g){
      for(const stage of transfer)assert.equal(take('transfer').stage,stage,'copy barrier');
      oldLayers++;newLayers++;
    }
    const domain=g?'output':'internal',m=columns[g];
    let alpha,beta,cursor=0;
    for(const stage of group){
      const e=take('supply');
      assert.deepEqual([e.domain,e.stage,e.m],[domain,stage,m],'pool order');
      if(stage==='rot'){
        alpha=e.alpha;beta=e.beta;allocate(alpha);allocate(beta);
      }
      assert.deepEqual([e.alpha,e.beta],[alpha,beta],'group scalar drift');
    }
    // Sum in units of 1/(2q), keeping each half until the very last step.
    auxTwice+=2*(2*m+1)+2+1;
    if(g)newLayers++;else oldLayers++;
    for(const {id,h} of groups[g]){
      const e=take('batch');
      assert.deepEqual([e.domain,e.id,e.h,e.decode],[domain,id,h,!g],'topology');
      assert.equal(e.start,cursor,'column cursor');
      cursor+=2*h;assert(cursor<=m);
      F+=h;J++;locals+=2*(h-1+2);
      if(e.decode)decodes++;
      if(g)newLayers++;else oldLayers+=2;
    }
    if(!g)for(let i=depth-1;i>=0;i--){
      assert.equal(take('index').i,i);index+=n-1+2;
    }
    const end=take('exhaust');
    assert.deepEqual([end.domain,end.start,cursor],[domain,m,m],'exhaustion');
  }
  let bound=0,sealed=0,locked=0;
  const diff=Array(K);
  for(let k=0;k<K*main.length;k++){
    const e=take('main'),i=e.i;
    assert(Number.isInteger(i)&&i>=0&&i<K);
    assert.equal(e.stage,main[state[i]++],'bucket order');
    assert.deepEqual([e.h,e.D,e.key],[cap(i)+1,D,'internal/B'],'layout or key');
    if(e.stage==='trees'){
      allocate(e.delta);diff[i]=e.delta;
      raw+=(e.h+1)*D;retained+=e.h*D;
      treeBytes+=D*(15+31*7*16+15*(e.h+1));
    }
    assert.equal(e.delta,diff[i],'tree group drift');
    switch(e.stage){
      case 'b/key':bound++;break;
      case 'project':assert.equal(bound,K,'all scalars before projection');break;
      case 'seal':sealed++;break;
      case 'shift':assert.equal(sealed,K,'all seals before shift');break;
      case 't0':locked++;break;
      case 'open':assert.equal(locked,K,'all right shares before opening');break;
      case 'guard':oldLayers++;break;
      case 'power':powers+=(e.h-1)*D-1+2;break;
    }
  }
  assert(state.every(j=>j===main.length));
  take('ready');assert.equal(pos,events.length);
  const cells=columns[0]+columns[1],mainCols=K*D;
  const twice=auxTwice+2*(N+65*K+2*K+3*n)+1;
  const offlineLayers=oldLayers+newLayers;
  const offline=Math.ceil(twice/2)+powers+locals+index+offlineLayers;
  const online=2*(N+1+n+1)+2*N+mainCols+
    (5*N/32+3+N+33)+(5*n/32+3+K/32+33)+(2*N/32+1+33)+layers+2;
  assert.equal(cells,2*F);assert.equal(decodes,J-1);
  return {mode:full?'full':'projected',columns,F,J,rot:744*cells,vole:[...columns.flatMap(m=>[m,2*m])],
    mainCols,raw,retained,trees:mainCols*31,cot:mainCols*31*8,treeBytes,twoBytes:cells*231,
    twice,oldLayers,newLayers,offlineLayers,onlineLayers:layers+2,
    offline,online,total:offline+online};
}
function audit(){
  const data=fixtures(),paper=verify(data);
  return data.runs.map((r,i)=>{
    const full=i===1,a=validate(trace(full),full),s=r.extraStats;
    assert.deepEqual([a.F,a.J,a.treeBytes,a.twoBytes,a.columns[0]+a.columns[1]],
      [s.mulCount,s.batchCount,r.treeBytes,r.twoBytes,r.twoCount]);
    assert.equal(a.offlineLayers,K+s.lengths['MAC.salt.0']/32);
    assert.equal(a.onlineLayers,r.lengths['MAC.salt.1']/32);
    assert.equal(Math.ceil(a.twice/2),paper[i].table2.rows[0]);
    assert.equal(a.total,paper[i].table2.numerator);
    return a;
  });
}
module.exports={trace,validate,audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
