#!/usr/bin/env bash
set -euo pipefail
cd /work/impl
make
mkdir -p results

FAULTS=(
  reg_audit
  window_fold
  window_trial
  restriction
  main_left_seal
  alice_proof
  bob_proof
  zerotest_mac
  return_proof
  refresh_open
)

echo "[" > results/exp7_faults.json
PORT=19200
FIRST=1
for F in "${FAULTS[@]}"; do
  PORT=$((PORT + 1))
  MODE="full"
  ./build/scalepsi --role alice --port $PORT --n 1024 --overlap 128 --mode $MODE --fault $F --threads 8 --json-out /tmp/fa_${F}.json >/dev/null 2>&1 &
  PIDA=$!
  sleep 0.08
  ./build/scalepsi --role bob --host 127.0.0.1 --port $PORT --n 1024 --overlap 128 --mode $MODE --fault $F --threads 8 --json-out /tmp/fb_${F}.json >/dev/null 2>&1 || true
  wait $PIDA || true
  if [ $FIRST -eq 0 ]; then echo "," >> results/exp7_faults.json; fi
  FIRST=0
  python3 -c "
import json
a = json.load(open('/tmp/fa_${F}.json'))
b = json.load(open('/tmp/fb_${F}.json'))
assert a['aborted'] and b['aborted'] and not a['verified'] and not b['verified'], f'Fault ${F} failed to abort!'
rec = {
  'fault': '${F}',
  'alice_aborted': a['aborted'], 'alice_msg': a['abort_msg'],
  'bob_aborted': b['aborted'], 'bob_msg': b['abort_msg'],
  'alice_last_stage': a['stages'][-1]['name'] if a['stages'] else '',
  'bob_last_stage': b['stages'][-1]['name'] if b['stages'] else '',
  'bytes_before_abort': a['offline_sent_bytes'] + a['offline_recv_bytes'] + a['online_sent_bytes'] + a['online_recv_bytes'],
  'output_released': a['verified'] or b['verified']
}
print('PASS fault ${F}:', rec['alice_last_stage'], '| A:', rec['alice_msg'], '| B:', rec['bob_msg'], '| bytes:', rec['bytes_before_abort'])
open('/tmp/frec.json','w').write(json.dumps(rec, indent=2))
"
  cat /tmp/frec.json >> results/exp7_faults.json
done
echo "]" >> results/exp7_faults.json
echo "ALL 10 MALICIOUS FAULT INJECTIONS PASSED!"
