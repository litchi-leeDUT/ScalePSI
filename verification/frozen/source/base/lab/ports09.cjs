'use strict';
// Fixed-size single-bucket pools. An endpoint sees just its local rows.
// Only byteCode's public linear maps are used from the round 03 replay.
const crypto=require('node:crypto');
const {byteCode}=require('./ports03.cjs');
const {vec,encode,decode}=require('./field02.cjs');
const {requireOK:check}=require('./config05.cjs');
const {bit,set}=require('./pool05.cjs');
const {extend,correlated}=require('./ot09.cjs');
const opposite=r=>r==='A'?'B':'A';
const scalar=()=>decode(crypto.randomBytes(16),1)[0];
function recipe(n){
  check(Number.isInteger(n)&&n>=1&&n<=16,'port size');
  const p=Math.ceil(189*n/32),t=Math.ceil(62*n/32),L=n*(n+1);
  const list=[];
  function add(label,sender,count,width){
    list.push({label,sender,count,width});
  }
  add('tree0','A',248*n,1);
  for(const [id,h] of [['old',p+t],['new',n]]){
    const old=id==='old',m=2*h;
    add(id+'/rot','A',744*m,0); // 0 means a two-bit ROT
    add(id+'/alpha','A',m,128);
    add(id+'/beta','B',2*m,128);
    for(const owner of ['A','B']){
      const a=owner==='A',s=opposite(owner);
      // Supply, local products and their proof masks, copy mask, table.
      const table=old?(a?2*L+n+1:L+2*n+1):0;
      const fields=(a?4:3)*m+h+(old?2:1)+1+table;
      add(id+'/'+owner+'/field',s,fields,128);
      add(id+'/'+owner+'/bit',s,old?194*n+128*h:n,1);
      if(old||a)add(id+'/'+owner+'/key127',s,n,127);
    }
  }
  return list;
}
function bank(rows){
  let cursor=0;
  return {
    take(n){
      check(Number.isInteger(n)&&n>0&&cursor+n<=rows.length,'line cursor');
      const start=cursor;cursor+=n;
      return rows.slice(start,cursor);
    },
    exhaust(){check(cursor===rows.length,'unused line');}
  };
}
async function generate(io,n,key,omega){
  const list=recipe(n),pool={},raw={},local={},banks=[];
  for(const sender of ['A','B']){
    const m=list.filter(x=>x.sender===sender).reduce((s,x)=>s+x.count*(x.width||1),0);
    pool[sender]=await extend(io,sender,m);
  }
  for(const {label,sender,count,width} of list){
    const [id,kind,type]=label.split('/');
    if(!width){
      raw[label]=pool[sender].take(count);
      continue;
    }
    const delta=io.role!==sender?undefined:type?(id==='old'?key:omega):scalar();
    const rows=await correlated(io,pool[sender],sender,label,count,width,delta);
    if(type){
      const b=bank(rows);banks.push(b);local[label]=b;
    }else raw[label]={rows,delta};
  }
  pool.A.exhaust();pool.B.exhaust();
  return {
    lines:(id,role,space,n)=>local[id+'/'+role+'/'+space].take(n),
    port(label){
      check(Object.hasOwn(raw,label),'spent port');
      const x=raw[label];delete raw[label];return x;
    },
    exhaust(){
      banks.forEach(b=>b.exhaust());
      check(!Object.keys(raw).length,'unused port');
    }
  };
}
const low2=x=>Number(x&3n);
// Each pair has exactly one right choice at all 744 positions. Only 616
// positions per column cross the wire as corrections.
async function twoRows(io,C,id,m,ot){
  const A=io.role==='A',choice=Buffer.alloc(77*m),adjust=Buffer.alloc(154*m);
  const left=[],right=[],branches=[],codes=[];
  for(let j=0;j<m;j++){
    const at=744*j;
    const input=vec(744,i=>A?low2(ot.first[at+i]^ot.second[at+i]):ot.choice[at+i]);
    const values=vec(A?2:1,r=>C.recover(input.map(x=>(x>>r)&1)));
    (A?left:right).push(...values.map(C.from));
    const bits=values.map(C.channels);
    const code=vec(744,i=>A?bits[0][i]+2*bits[1][i]:bits[0][i]);
    branches.push(input);codes.push(code);
    let off=616*j;
    for(let i=0;i<744;i++){
      const x=input[i]^code[i];
      if(i<384&&i%24<8){check(x===0,'systematic');continue;}
      if(A)adjust[off>>2]|=x<<(2*(off&3));
      else set(choice,off,x);
      off++;
    }
    check(off===616*(j+1),'ROT packing');
  }
  const d=await io.frame(id+'/rot/d','B',choice.length,choice);
  const e=await io.frame(id+'/rot/e','A',adjust.length,adjust);
  const shares=[];
  for(let j=0;j<m;j++){
    let off=616*j;
    const z=vec(744,i=>{
      const k=744*j+i;
      let v=low2(A?ot.first[k]:ot.picked[k]);
      if(i>=384||i%24>=8){
        v^=A?bit(d,off)*branches[j][i]:codes[j][i]*((e[off>>2]>>(2*(off&3)))&3);
        off++;
      }
      return v;
    });
    for(let r=0;r<2;r++)shares.push(C.project(z.map(x=>(x>>r)&1)));
  }
  return {left,right,shares};
}
function treeHash(sid,id){
  const b=Buffer.alloc(52);
  crypto.hash('sha256','SP06/'+sid+'/tree0/'+id+'/','buffer').copy(b);
  return (tag,x)=>{
    b.writeUInt32LE(tag,32);
    b.writeBigUInt64LE(BigInt.asUintN(64,x),36);b.writeBigUInt64LE(x>>64n,44);
    const d=crypto.hash('sha256',b,'buffer');
    return d.readBigUInt64LE()|(d.readBigUInt64LE(8)<<64n);
  };
}
// Sender expands the full tree. Receiver only visits known nodes.
function puncture(C,hash,h,rows,delta,addr,packet){
  const A=delta!==undefined,bitAt=j=>(addr>>(7-j))&1;
  const q=j=>rows[j].t^(A&&bitAt(j)?delta:0n);
  const words=A?[]:decode(packet,7);
  let nodes=[],hole=bitAt(0);
  if(A)nodes=[q(0),q(0)^delta];else nodes[1-hole]=q(0);
  for(let j=1;j<8;j++){
    const width=1<<j,next=Array(2*width);
    let w=q(j);
    for(let i=0;i<width;i++){
      if(!A&&i===hole)continue;
      const l=hash(width+i,nodes[i]);
      next[2*i]=l;next[2*i+1]=l^nodes[i];
      w^=A?l:next[2*i+1-bitAt(j)];
    }
    hole=hole*2+bitAt(j);
    if(A)words.push(w);else next[hole^1]=w^words[j-1];
    nodes=next;
  }
  if(A)encode(words).copy(packet);
  const plain=Buffer.alloc(h),weight=Buffer.alloc(h);
  for(let i=0;i<256;i++){
    if(!A&&i===hole)continue;
    for(let k=0;k*16<h;k++){
      const leaf=encode([hash(512+16*i+k,nodes[i])]);
      for(let j=0;j<16&&16*k+j<h;j++){
        const at=16*k+j;
        plain[at]^=leaf[j];weight[at]^=C.times(i,leaf[j]);
      }
    }
  }
  return {plain,weight};
}
async function trees(io,C,n,{rows,delta}){
  const A=io.role==='A',h=n+2,stride=31*112+15*h,packet=Buffer.alloc(n*stride);
  const swap=Buffer.alloc(15*n),left=[],right=[],shares=[],choices=[];
  check(rows.length===248*n&&A===(delta!==undefined),'tree shape');
  if(!A)for(let j=0;j<n;j++){
    const r=vec(31,i=>vec(8,k=>1-Number(rows[(31*j+i)*8+k].v)).reduce((x,v)=>2*x+v,0));
    right.push(C.from(r.slice(0,16)));
    const c=C.extend(r.slice(0,16));
    choices.push(c);
    for(let i=16;i<31;i++)swap[15*j+i-16]=r[i]^c[i];
  }
  const sigma=await io.frame('tree0/swap','B',swap.length,swap);
  function compute(data){
    for(let j=0;j<n;j++){
      const base=j*stride;
      const trees=vec(31,i=>{
        const id=j*31+i,addr=A?(i<16?0:sigma[15*j+i-16]):choices[j][i];
        return puncture(C,treeHash(io.sid,id),h,rows.slice(8*id,8*id+8),delta,addr,
          data.subarray(base+112*i,base+112*(i+1)));
      });
      for(let r=0;r<h;r++){
        const v=trees.map(x=>x.plain[r]);
        if(A){
          left.push(C.from(v.slice(0,16)));
          const x=C.extend(v.slice(0,16));
          for(let i=16;i<31;i++)data[base+31*112+h*(i-16)+r]=x[i]^v[i];
        }
        shares.push(C.join(trees.map((x,i)=>{
          if(A)return x.weight[r];
          const d=i<16?0:data[base+31*112+h*(i-16)+r];
          return x.weight[r]^C.times(choices[j][i],v[i]^d);
        })));
      }
    }
  }
  if(A)compute(packet);
  const wire=await io.frame('tree0/path','A',packet.length,packet);
  if(!A)compute(wire);
  return {left,right,shares};
}
module.exports={recipe,generate,bank,twoRows,trees,byteCode};
