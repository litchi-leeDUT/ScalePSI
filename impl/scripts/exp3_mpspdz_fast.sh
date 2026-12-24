#!/usr/bin/env bash
cd /opt/mp-spdz
cp /work/impl/build/mascot-party.x ./mascot-party.x
chmod +x ./mascot-party.x
Scripts/setup-ssl.sh 2 >/dev/null 2>&1 || true

cat > Programs/Source/psi_arith_sort.mpc << 'EOF'
from Compiler.types import sint
from Compiler.library import for_range_opt
from Compiler import sorting

n = int(program.args[1]) if len(program.args) > 1 else 64
keys = sint.Array(2 * n)
@for_range_opt(n)
def _(i):
    keys[i] = sint.get_input_from(0)
    keys[n + i] = sint.get_input_from(1)

sorting.radix_sort(keys, keys, n_bits=32)
flags = sint.Array(2 * n - 1)
@for_range_opt(2 * n - 1)
def _(i):
    flags[i] = (keys[i] == keys[i + 1])
res = (sum(flags) >= min(100, n // 2))
print_ln('THRESHOLD_BIT=%s', res.reveal())
EOF

mkdir -p /work/impl/results
echo "[" > /work/impl/results/exp3_mpspdz.json
FIRST=1

for N in 64 128; do
  echo "=== MP-SPDZ MASCOT n=$N ==="
  python3 ./compile.py -F 64 psi_arith_sort $N >/tmp/mp_c_${N}.log 2>&1
  python3 -c "
n=$N
ov=min(100, n//2)
with open('Player-Data/Input-P0-0','w') as f:
    f.write('\n'.join(str(1000+i if i<ov else 1000000+i) for i in range(n)) + '\n')
with open('Player-Data/Input-P1-0','w') as f:
    f.write('\n'.join(str(1000+i if i<ov else 2000000+i) for i in range(n)) + '\n')
"
  ./mascot-party.x -v -N 2 -p 0 -h 127.0.0.1 -pn 15600 psi_arith_sort-${N} >/tmp/mp0_${N}.log 2>&1 &
  P0=$!
  ./mascot-party.x -v -N 2 -p 1 -h 127.0.0.1 -pn 15600 psi_arith_sort-${N} >/tmp/mp1_${N}.log 2>&1 || true
  wait $P0 || true
  if [ $FIRST -eq 0 ]; then echo "," >> /work/impl/results/exp3_mpspdz.json; fi
  FIRST=0
  python3 -c "
import re, json
t0 = open('/tmp/mp0_${N}.log').read()
t1 = open('/tmp/mp1_${N}.log').read()
on_m = re.search(r'Spent\s+([0-9.]+)\s+seconds\s+\(([0-9.]+)\s+MB,\s+(\d+)\s+rounds.*?\)\s+on the online phase and\s+([0-9.]+)\s+seconds\s+\(([0-9.]+)\s+MB,\s+(\d+)\s+rounds', t0)
tot_m = re.search(r'Time\s*=\s*([0-9.]+)\s*seconds', t1)
g_m = re.search(r'Global data sent\s*=\s*([0-9.]+)\s*MB', t1)
b_m = re.search(r'THRESHOLD_BIT=(\d+)', t0)
rec = {
  'protocol': 'MP-SPDZ MASCOT (2PC Malicious, 128-bit field, 32-bit keys, Oblivious Radix Sort)',
  'n': $N,
  'online_s': float(on_m.group(1)) if on_m else None,
  'online_mb_per_party': float(on_m.group(2)) if on_m else None,
  'online_mb_total': round(2 * float(on_m.group(2)), 3) if on_m else None,
  'online_rounds': int(on_m.group(3)) if on_m else None,
  'offline_s': float(on_m.group(4)) if on_m else None,
  'offline_mb_per_party': float(on_m.group(5)) if on_m else None,
  'offline_mb_total': round(2 * float(on_m.group(5)), 3) if on_m else None,
  'offline_rounds': int(on_m.group(6)) if on_m else None,
  'total_s': float(tot_m.group(1)) if tot_m else None,
  'global_sent_mb': float(g_m.group(1)) if g_m else None,
  'threshold_bit': int(b_m.group(1)) if b_m else None,
}
print('PARSED:', json.dumps(rec))
open('/tmp/mprec.json','w').write(json.dumps(rec, indent=2))
"
  cat /tmp/mprec.json >> /work/impl/results/exp3_mpspdz.json
done
echo "]" >> /work/impl/results/exp3_mpspdz.json
cat /work/impl/results/exp3_mpspdz.json
