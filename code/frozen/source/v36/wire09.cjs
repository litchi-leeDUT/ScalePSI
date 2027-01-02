'use strict';
// Full-mode framing scenario. Expand each old logical record, then split
// oversized bodies before taking the next message. Does not run the circuit.
const assert=require('node:assert/strict');
const {createHash}=require('node:crypto');
const {schedule}=require('../base/lab/wire04.cjs');
const {header}=require('../base/lab/channel05.cjs');
const {dictionary}=require('../lab/replay08/wire.cjs');
const {account}=require('../lab/replay08/audit.cjs');
const roles=['A','B'],sum=(xs,f)=>xs.reduce((s,x)=>s+f(x),0);
const totals=(A=0,B=0)=>({A,B,total:A+B});
const max=4194304;
function after(dense=false){
  const {frames}=schedule(true,'checked09');
  const records=[],parts={};
  let one=false,index=0,singles=0,columns=0;
  for(const {scope,phase,tag,role,bytes} of frames){
    let n=bytes,kind=scope==='online'?'online':scope==='aux'?'aux':'main';
    if(kind==='aux'){
      const output=phase==='auxiliary/output',m=output?65536:1103712;
      if(tag==='adjust'||tag==='choice')kind='rot';
      if(tag==='controls'||output&&tag==='mullocal'&&role===0){one=true;singles++;}
      if(tag==='indices')index++;
      if(tag==='choice')columns+=dense?bytes/77:m;
      if(!dense){
        if(tag==='choice')n=15*m;
        if(tag==='adjust')n=464*m;
        if(['blindB','mulb','multopen'].includes(tag))n=16*m;
        if(['blindA','mula','muls','mult'].includes(tag))n=32*m;
        if(one&&((['mullocal','mul.response'].includes(tag)&&role===1)||(tag==='mul.rho'&&role===0)))continue;
        if(one&&['muldx','muldy'].includes(tag))n/=2;
        if(index===1&&tag.startsWith('indices'))continue;
      }
      if(tag==='muldy')one=false;
    }else if(kind==='main'){
      if(['swap','tree'].includes(tag))kind='bucketTrees';
      if(!dense&&tag==='keyShare'&&scope!=='main0')continue;
      if(!dense&&tag==='representatives')n=(Number(scope.slice(4))<512?65:64)*229*16;
    }
    assert(Number.isSafeInteger(n)&&n>0);
    const p=parts[kind]??=totals();
    p[roles[role]]+=n;p.total+=n;
    records.push({phase:kind==='online'?3:2,tag:scope+'/'+tag,role:roles[role],n});
  }
  assert.deepEqual([singles,index,columns],[34,33,dense?2*(585648+65536):1169248]);
  function tally(i,label){
    const rows=records.filter(x=>x.phase===i);
    const payload=totals(...roles.map(r=>sum(rows.filter(x=>x.role===r),x=>x.n)));
    for(const role of roles)rows.push({phase:i,role,tag:label,n:32});
    const digest=createHash('sha256'),wire=totals();
    let frames=0,heads=0;
    for(const r of rows)for(let j=0;j*max<r.n;j++){
      const n=Math.min(max,r.n-max*j);
      const h=header(i,r.role,frames++,r.tag+'/'+j,n);
      assert.equal(h.readUInt32BE(12),n);
      digest.update(h);heads+=h.length;wire[r.role]+=h.length+n;wire.total+=h.length+n;
    }
    assert.equal(payload.total+64+heads,wire.total);
    return {payload,wire,logical:rows.length-2,confirmation:64,frames,extraChunks:frames-rows.length,
      headers:heads,extra:heads+64,phaseLocalDigest:digest.digest('hex')};
  }
  const conversion=tally(2,'prepared'),online=tally(3,'deliver');
  assert.equal(conversion.payload.total,dense?2566220336:2915029168);
  assert.deepEqual(online.payload,totals(6202016,8664880));
  assert(online.extra<=65536);
  return {max,parts,columns,conversion,online,unusedReserve:65536-online.extra};
}
function generation(plan){
  const {frames,bill,blocks,ws}=plan,d=dictionary(frames),a=account(frames,true);
  const {tally:{correlation:r},ext}=a;
  for(const [i,x] of frames.entries()){
    const h=header(1,x.role,i+4,x.tag,x.len);
    assert(d.decode(d.encode(h),i+4).equals(h));
  }
  d.complete(frames.length+4);
  const calls=ext.length,base=8448*calls,tail=2048*calls,checks=128*calls;
  assert(calls===2*blocks.length&&ext.every(x=>x.complete&&x.check===128));
  assert.equal(base+tail+checks,bill.calls);
  const lines={};
  const add=(k,r,n)=>{
    const p=lines[k]??=totals();
    p[r]+=n;p.total+=n;
  };
  let k=0,nextExt=0;
  for(const group of ws){
    for(const b of group){
      const F=b.kind==='field',T=F?31*b.g:b.t*b.g;
      const u=F?248*b.g:128*b.g,paths=F?112*T:16*(128*b.g-T);
      const expect=(last,role,len)=>{
        const x=frames[k++];
        assert.deepEqual([x.tag.split('/').at(-1),x.role,x.len],[last,role,len]);
      };
      for(const [sender,count] of [[b.H,u],[b.V,128]]){
        const e=ext[nextExt++];
        assert.deepEqual([e.first,e.sender,e.coords],[k,sender,count]);
        const receiver=sender==='A'?'B':'A';
        add('matrix',receiver,16*count);
        add('extensions',receiver,4224+2048+64);
        add('extensions',sender,4224+64);
        k+=10;
      }
      if(F){expect('code',b.V,1935*b.g);add('syndrome',b.V,1935*b.g);}
      const payload=F?15*b.g*b.n:0;
      const align=F?16*(b.g-1)*b.n:(T-1)*Math.ceil(b.n/8);
      const sacrifice=F?(T-16)*65:(T-1)*40;
      expect('path',b.H,paths+payload+align+sacrifice);
      add('paths',b.H,paths);add('RS',b.H,payload);
      add('alignment',b.H,align);add('tailAlignment',b.H,sacrifice);
      for(const [tag,role,n] of [['seed',b.V,32],['fold',b.H,F?64*(16+T):24*(1+128*b.g)],
        ['mix',b.V,16*b.g],['d',b.H,16],['digest',b.H,32],['answer',b.V,16]]){
        expect(tag,role,n);add(tag,role,n);
      }
    }
    for(const role of ['A','B','A']){
      const x=frames[k++];assert(x.role===role&&x.len===32);
      add('refresh',role,x.len);
    }
  }
  for(const x of frames.slice(k)){
    assert(x.tag==='ports'||x.tag.startsWith('r6/'));
    add(x.tag==='ports'?'ports':'restricted',x.role,x.len);
  }
  for(const role of roles){
    add('headers',role,frames.filter(x=>x.role===role).length*12);
    assert.equal(sum(Object.values(lines),x=>x[role]),r[role]);
  }
  assert.equal(lines.paths.total+lines.RS.total+lines.matrix.total,bill.main+bill.other);
  assert.equal(r.payload,sum(Object.values(bill),x=>x));
  return {lines,calls,baseOTs:128*calls,base,tail,checks,tailColumns:128*calls,
    extensionSwitches:a.extensionSwitches,dictionary:d.digest,...r,wire:r.A+r.B};
}
module.exports={after,generation};
