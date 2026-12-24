'use strict';
const a=require('node:assert/strict');
const {head,parse,config,stats,point,name}=require('./plan38.cjs');
function gate(state,r,ok,pivot,length){
  if(state.stop||state.delivered)return false;
  if(!ok){state.stop=true;return false;}
  state.next++;
  if(state.next===pivot)state.submits++;
  if(state.next===length)state.delivered=true;
  return true;
}
// Calls semanticVerify AFTER successful syntax parsing. Semantic checks are
// obligations of the protocol, not supplied from the network. No default pass.
function machine(c,semanticVerify,onFrame){
  a.equal(typeof semanticVerify,'function');a.equal(typeof onFrame,'function');
  const pivot=c.logical.findIndex(r=>r.tag==='refresh.commit');
  const state={next:0,submits:0,stop:false,delivered:false};
  let next=0,body=[];
  function consume(header,payload){
    if(state.stop||state.delivered)return false;
    const f=c.transport[next],r=c.logical[f.slot];
    const seen=x=>Buffer.isBuffer(x)?Buffer.from(x):null;
    const h=seen(header),b=seen(payload);
    onFrame(next,seen(h),seen(b));
    if(!h||!b||!head(f).equals(h)||b.length!==f.len){
      state.stop=true;return false;
    }
    ++next;body.push(b);
    if(f.part+1<r.pieces)return true;
    const data=body.length===1?body[0]:Buffer.concat(body);body=[];
    return gate(state,r,parse(r,data)&&semanticVerify(r,data)===true,pivot,c.logical.length);
  }
  return {consume,snapshot:()=>({...state,frame:next})};
}
function run(){
  const c=config(),s=stats(c),N=c.logical.length;
  a.deepEqual(s,require('./plan38.json'));
  const base={next:0,stop:false,delivered:false,submits:0};
  for(const r of c.logical){
    const cut={...base};a(!gate(cut,r,false,s.pivot,N));a.equal(cut.stop,true);
    a.equal(cut.submits,Number(r.slot>=s.pivot));a(!cut.delivered);
    a(!gate(cut,r,true,s.pivot,N));a.equal(cut.next,r.slot);
    a(gate(base,r,true,s.pivot,N));
  }
  a.equal(base.submits,1);a(base.delivered);
  let total=0;
  for(const f of c.transport){
    const h=head(f);a.equal(h.length,12);a.equal(h.readUInt32BE(),total++);
    const bad=Buffer.from(h);bad[0]^=1;a(!bad.equals(head(f)));
  }
  for(const how of ['refuse','short','wrongsender','extra','semantic','pass']){
    let count=0,log=0;
    const m=machine(c,()=>{count++;return how!=='semantic';},()=>{log++;});
    const h=head(c.transport[0]);
    if(how==='wrongsender')h[7]=66;
    const ok=m.consume(h,how==='refuse'?null:Buffer.alloc(how==='extra'?33:how==='short'?31:32));
    a.equal(ok,how==='pass');a.equal(count,Number(how==='pass'||how==='semantic'));
    a.equal(log,1);
    if(!ok){a(!m.consume(h,Buffer.alloc(32)));a.equal(log,1);}
  }
  for(const i of ['A','B']){
    const h=c.logical.find(x=>x.tag==='refresh.open'&&x.sender===i);
    const other=c.logical.find(x=>x.tag==='refresh.commit'&&x.sender!==i);
    a(other.slot<h.slot);a(h.slot>s.pivot);
  }
  const sid=Buffer.alloc(32),r=c.logical[0];
  a(!name(sid,r,'seal','A',[32],[Buffer.from('ab')]).equals(name(sid,r,'seal','A',[32],[Buffer.from('a'),Buffer.from('b')])));
  const canonical=Buffer.from('036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296','hex');
  a(point(canonical));a(point(Buffer.alloc(33)));a(!point(Buffer.alloc(33,255)));
  canonical[0]=0;a(!point(canonical));
  for(const t of ['ratio','point','offset']){
    const q={type:t,bytes:16},v=Buffer.alloc(16);
    a.equal(parse(q,v),t==='offset');v[15]=128;a.equal(parse(q,v),t!=='offset');
  }
  const tau=c.logical.find(r=>r.type==='tau');a(!parse(tau,Buffer.alloc(tau.bytes)));
  const seq=c.logical.filter(r=>r.phase===3);
  a.deepEqual(seq.filter(r=>r.type==='point').map(r=>r.tag),['alpha','alpha']);
  a.equal(seq.find(r=>r.tag==='returnPoint').type,'field');
  console.log('OK',s.logical,'abstract stop positions,',s.frames,'headers, single submission at',s.pivot,'and final consent');
}
module.exports={machine};
if(require.main===module)run();
