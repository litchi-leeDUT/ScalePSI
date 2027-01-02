'use strict';
// Counterfactual only. The live endpoint cannot run this size. No capture,
// clock, memory, network or input is used. Output is intentionally distinct
// from a test record and from the physical measurement schema.
const assert=require('node:assert/strict');
const {audit}=require('./schedule03.cjs');
function floor(full){
  assert.equal(full.mode,'full');
  const m=full.columns.reduce((a,b)=>a+b,0);
  assert.equal(full.rot,744*m);
  assert.equal(full.cot,248*full.mainCols);
  assert.deepEqual(full.vole,full.columns.flatMap(k=>[k,2*k]));
  const vole=full.vole.reduce((a,b)=>a+b,0);
  // An extended OT uses 128 matrix bits. A correlated bit also sends
  // a 128-bit correction. A field line aggregates 128 correlated bits.
  const raw={
    twoBitROT:16*full.rot,
    treeCOT:32*full.cot,
    longVOLE:32*128*vole,
    supplyBindings:32*128*(2+2+2+1)*m
  };
  const payloadFloor=Object.values(raw).reduce((a,b)=>a+b,0);
  assert(Number.isSafeInteger(payloadFloor));
  return {kind:'conditional-payload-floor-only',measured:false,
    assumption:'v32 full topology, distinct ROT per coordinate, ot06 dense matrix and COT adjustment',
    excluded:'other lines, base points, padding, checks, headers, all preprocessing after raw ports, online',
    raw,payloadFloor};
}
module.exports={floor};
if(require.main===module)console.log(JSON.stringify(floor(audit()[1]),null,2));
