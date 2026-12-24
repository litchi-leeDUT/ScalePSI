'use strict';
// Source-shaped reconstruction and exact integer accounting. Counts are
// derived from the grammar, not from observing private protocol traffic.
const assert=require('node:assert/strict');
const {schedule}=require('./wire04.cjs');
const {treeID,typedTree,prefix,counter}=require('./oracle04.cjs');
const {fixtures,verify}=require('./ledger.cjs');
const {budget}=require('./relations02.cjs');
const {audit:offline}=require('./schedule03.cjs');
const n=65536,N=66048,K=1024,D=229;
const sum=xs=>xs.reduce((a,b)=>a+b,0);

function domains(sites,walk=true) {
  const names=new Set(),byLabel={},seq=new Map();
  let joint=0,residue=0,left=0,blocks=0,unused=0;
  function unique(s) {
    assert(!names.has(s),'reused namespace');
    names.add(s);
  }
  const buf=Buffer.alloc(8);
  for(const a of sites) {
    assert(Number.isSafeInteger(a.count)&&a.count>0);
    const i=seq.get(a.scope)??0;
    if(a.kind==='left'){
      assert.equal(a.domain,'old');left++;
      assert(a.root.endsWith('/'+a.scope+'/left/0/'+a.label+'/'));
      unique(prefix(a,0).toString());continue;
    }
    assert(a.root.endsWith('/'+a.scope+'/'+i+'/'+a.kind+'/'+a.label+'/'),'sequence');
    seq.set(a.scope,i+1);
    for(const role of [0,1])unique(prefix(a,role).toString());
    if(a.kind==='joint'){
      unique(a.root+'expand/');joint++;
      assert.equal(a.blocks,Math.ceil(a.count/2));
      byLabel[a.label]=(byLabel[a.label]??0)+a.blocks;
      unused+=a.count%2;blocks+=a.blocks;
      if(walk)for(let j=0;j<a.blocks;j++) {
        counter(a,j,buf);
        assert.equal(buf.readUInt32LE(0),j);
        assert.equal(buf.readUInt32LE(4),0);
      }
    } else {assert.equal(a.kind,'residue');residue++;}
  }
  assert.equal(seq.size,K+2);assert.equal(left,K);
  // All valid tree IDs are strictly increasing, with gaps at group boundaries.
  // Tags form an independent product. No need to materialize 11 billion tuples.
  let trees=0,prev=-1n;
  if(walk)for(let g=0;g<K;g++)for(let j=0;j<D;j++)for(let t=0;t<31;t++) {
    const id=treeID(g,j,t);
    assert(id>prev);prev=id;trees++;
  }
  else trees=31*K*D;
  const tags=new Set(),scope=Buffer.alloc(32),seed=Buffer.alloc(16);
  function tag(x){
    const b=typedTree(scope,0,0,0,x,seed);
    assert.equal(b.readInt32LE(12),x);
    tags.add(x);
  }
  for(let j=2;j<256;j++)tag(j);
  for(let i=0;i<256;i++)for(let k=0;k<5;k++)tag(512+16*i+k);
  assert.equal(tags.size,1534);
  const commits=2*(joint+residue)+left;
  const nonTree=2*commits+2*blocks+2*K; // include redundant table reads and scope hashes
  const envelope=nonTree+2*trees*tags.size+2*commits+blocks;
  return {names:names.size,joint,residue,left,blocks,unused,byLabel,trees,tags:tags.size,
    commits,nonTree,envelope};
}

function degrees(frames,role) {
  const phases=new Map();
  for(const f of frames) {
    if(f.scope!=='online'||f.phase==='refresh')continue;
    const d=f.check==='proof'&&f.role===role?34:f.check==='residue'?1:0;
    phases.set(f.phase,(phases.get(f.phase)??0)+d);
  }
  return {phases:phases.size,D:sum([...phases.values()])};
}
function partition(whole,off,info,deg,role) {
  const {points,counts}=budget(n,N,K,D);
  const folds=sum(counts.map(m=>m-1)),tests=sum(points);
  assert.equal(whole[4],tests);
  assert.equal(whole[5],folds+3*34);
  assert.equal(whole[6],info.residue);
  assert.equal(whole[6],off.offlineLayers+off.onlineLayers);
  const active=role===0?2:1;
  assert.equal(deg,34*active+off.onlineLayers,'degree');
  // Work in half units. Both auxiliaries are inside row 1. The last
  // half-unit of the rounded row is slack, as is Bob's term on side A.
  const aux2=2,main2=role===1?1:0;
  const rest2=2*(N+67*K+4*off.F+2*2+3*n);
  assert.equal(rest2+aux2+1,off.twice);
  const spare2=2*whole[0]-rest2-aux2-main2;
  assert.equal(spare2,role===1?1:2);
  const unusedProofs=34*(3-active);
  const used2=rest2+aux2+main2+2*(sum(whole.slice(1,4))+tests+folds+off.offlineLayers+deg);
  assert.equal(used2+spare2+2*unusedProofs,2*sum(whole),'composition');
  return {deg,used2,spare2,unusedProofs};
}
// Sufficient caps for the numerical implication, not observations. Each
// physical query belongs to one address family, even if asked after a stop.
// earlyRefresh is a subset of other. It does not create another charge.
function queryBudget(info,caps) {
  const names=['tree','old','output','main','online','other','earlyRefresh'];
  assert.deepEqual(Object.keys(caps).sort(),names.slice().sort());
  for(const name of names)assert(typeof caps[name]==='bigint' && caps[name]>=0n,name);
  const {tree,old,output,main,online,other,earlyRefresh}=caps;
  assert(earlyRefresh<=other,'refresh subset');
  const Qres=old+output+main+online,Qhit=tree+Qres;
  const B=BigInt(info.envelope)+Qhit+other;
  const ceiling=1n<<40n;
  const H=1n<<256n,q=1n<<128n;
  // Six quadratic slots (including scope hashes) and a single refresh term.
  const upper256=6n*B*B+earlyRefresh;
  assert(upper256<=8n*B*B);
  return {Qres,Qhit,B,earlyRefresh,upper256,within:Qhit<=ceiling&&B<=ceiling,
    oracleNumerator:Qhit*(H/q)+8n*B*B};
}
function audit(walk=true){
  const data=fixtures(),paper=verify(data),old=offline();
  return data.runs.map((raw,index)=>{
    const full=raw.exact,off=old[index];
    const {frames,sites}=schedule(full,full?'run_full':'run_projected');
    const info=domains(sites,walk),totals={},labels={online:{},aux:{}};
    for(const [i,f] of frames.entries()){
      assert.equal(i,f.serial);
      const kind=f.codec==='adapter'?(f.scope==='aux'?'two':'tree'):
        f.scope.startsWith('main')?'main':f.scope;
      totals[kind]=(totals[kind]??0)+f.bytes;
      if(labels[kind]){
        const k=f.tag+'.'+f.role;
        labels[kind][k]=(labels[kind][k]??0)+f.bytes;
      }
    }
    assert.deepEqual(labels.online,raw.lengths);
    assert.deepEqual(labels.aux,raw.extraStats.lengths);
    assert.deepEqual(totals,{tree:raw.treeBytes,two:raw.twoBytes,main:raw.offlineConversion,
      aux:raw.auxiliary,online:raw.bytes});
    const online=frames.filter(f=>f.scope==='online').length;
    assert.equal(online,raw.frames);
    const rows=paper[index].table2.rows;
    const sides=[0,1].map(role=>{
      const {phases,D}=degrees(frames,role);
      assert.equal(phases,full?31:35);
      return {phases,...partition(rows,off,info,D,role)};
    });
    assert.equal(sum(rows),off.total);
    return {mode:off.mode,frames:frames.length,online,totals,info,sides,C:sum(rows)};
  });
}
module.exports={domains,degrees,partition,queryBudget,audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
