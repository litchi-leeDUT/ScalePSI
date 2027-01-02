'use strict';
// A fixed public list of SP05 correlation headers. No dictionary or label
// is learned from the peer. Other phases retain the original SP05 codec.
const {createHash}=require('node:crypto');
const assert=require('node:assert/strict');
const {header}=require('../../base/lab/channel05.cjs');
function compact(h){
  assert(h[4]===1&&h.length===16+h.readUInt16BE(6));
  const b=Buffer.alloc(12);
  b.write('S8');b[2]=h[4];b[3]=h[5];
  h.copy(b,4,8,16);
  return b;
}
function dictionary(frames){
  assert(Array.isArray(frames)&&frames.length&&frames.length<=100000);
  const entries=frames.map(({phase,tag,role,len},i)=>{
    assert(phase==='correlation'&&(role==='A'||role==='B'));
    return header(1,role,4+i,tag,len);
  });
  const h=createHash('sha256').update('ScalePSI36/replay08/correlation/12/');
  for(const entry of entries)h.update(entry);
  const digest=h.digest('hex');
  return {
    digest,
    context(base){
      assert.match(base,/^[a-f0-9]{64}$/);
      return createHash('sha256').update('S8/'+base+'/'+digest).digest('hex');
    },
    encode(full){
      const want=entries[full.readUInt32BE(8)-4];
      assert(want&&want.equals(full),'schedule mismatch');
      return compact(want);
    },
    decode(short,serial){
      const want=entries[serial-4];
      assert(want&&compact(want).equals(short),'compact header');
      return Buffer.from(want);
    },
    complete(serial){assert.equal(serial,4+entries.length);}
  };
}
module.exports={dictionary};
