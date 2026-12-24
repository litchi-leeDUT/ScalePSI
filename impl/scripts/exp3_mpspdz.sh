#!/usr/bin/env bash
set -euo pipefail
cd /opt/mp-spdz

# Build 2-party malicious MASCOT binary (mascot-party.x) if not already present
if [ ! -x ./mascot-party.x ]; then
  echo "[MP-SPDZ] Building mascot-party.x ..."
  make -j8 mascot-party.x
fi

# Generate SSL keys for 2 parties
Scripts/setup-ssl.sh 2 >/dev/null 2>&1 || true

# Write cardinality-hiding Circuit-PSI program in MP-SPDZ:
# Takes n keys from P0 and n keys from P1, performs oblivious radix sort on 2n tagged keys,
# adjacent equality check (strictly hiding intersection cardinality), and computes threshold bit
# 1{|X cap Y| >= 100} (same functionality as ScalePSI + threshold).
cat > Programs/Source/psi_card_hide.mpc << 'EOF'
import sys
from Compiler.types import sint, Array, Matrix
from Compiler.library import for_range_opt
from Compiler import sorting

n = int(program.args[1]) if len(program.args) > 1 else 1024
program.use_edabit(True)

# P0 inputs X (n keys), P1 inputs Y (n keys)
# Tag each element with (key, owner_bit) and obliviously sort 2n elements
keys = sint.Array(2 * n)
owners = sint.Array(2 * n)

@for_range_opt(n)
def _(i):
    keys[i] = sint.get_input_from(0)
    owners[i] = sint(0)
    keys[n + i] = sint.get_input_from(1)
    owners[n + i] = sint(1)

# Oblivious radix sort by key (64-bit keys for standard PSI comparison; hides all match positions & count!)
sorting.radix_sort(keys, keys, n_bits=64)

# Adjacent equality test -> secret match flags (cardinality completely hidden!)
flags = sint.Array(2 * n - 1)
@for_range_opt(2 * n - 1)
def _(i):
    flags[i] = (keys[i] == keys[i + 1])

# Compute secret cardinality & reveal ONLY 1 threshold bit: (sum >= 100)
total = sum(flags)
res = (total >= 100)
print_ln('THRESHOLD_BIT=%s', res.reveal())
EOF

mkdir -p /work/impl/results
echo "[" > /work/impl/results/exp3_mpspdz.json
FIRST=1

for N in 256 1024 4096; do
  echo "=== MP-SPDZ MASCOT Cardinality-Hiding PSI n=$N ==="
  python3 ./compile.py -F 128 psi_card_hide $N >/tmp/mp_comp_${N}.log 2>&1
  # Prepare inputs for P0 and P1 (overlap = 128)
  python3 -c "
n=$N
ov=min(128, n//2)
with open('Player-Data/Input-P0-0','w') as f:
    f.write(' '.join(str(1000+i if i<ov else 1000000+i) for i in range(n)) + '\n')
with open('Player-Data/Input-P1-0','w') as f:
    f.write(' '.join(str(1000+i if i<ov else 2000000+i) for i in range(n)) + '\n')
"
  ./mascot-party.x -N 2 -p 0 -h 127.0.0.1 -pn 15500 psi_card_hide-$N >/tmp/mp_p0_${N}.log 2>&1 &
  P0=$!
  ./mascot-party.x -N 2 -p 1 -h 127.0.0.1 -pn 15500 psi_card_hide-$N >/tmp/mp_p1_${N}.log 2>&1
  wait $P0
  echo "--- P0 Output (n=$N) ---"
  cat /tmp/mp_p0_${N}.log
  if [ $FIRST -eq 0 ]; then echo "," >> /work/impl/results/exp3_mpspdz.json; fi
  FIRST=0
  python3 -c "
import re, json
txt = open('/tmp/mp_p0_${N}.log').read()
t_m = re.search(r'Time\s*=\s*([0-9.]+)\s*seconds', txt)
d_m = re.search(r'Data sent\s*=\s*([0-9.]+)\s*MB\s*in\s*~([0-9]+)\s*rounds', txt)
g_m = re.search(r'Global data sent\s*=\s*([0-9.]+)\s*MB', txt)
b_m = re.search(r'THRESHOLD_BIT=(\d+)', txt)
rec = {
  'protocol': 'MP-SPDZ MASCOT (2PC Malicious, Oblivious Radix Sort)',
  'n': $N,
  'time_s': float(t_m.group(1)) if t_m else None,
  'p0_sent_mb': float(d_m.group(1)) if d_m else None,
  'rounds': int(d_m.group(2)) if d_m else None,
  'global_sent_mb': float(g_m.group(1)) if g_m else None,
  'threshold_bit': int(b_m.group(1)) if b_m else None,
}
print('PARSED:', rec)
open('/tmp/mprec.json','w').write(json.dumps(rec, indent=2))
"
  cat /tmp/mprec.json >> /work/impl/results/exp3_mpspdz.json
done
echo "]" >> /work/impl/results/exp3_mpspdz.json
echo "MP-SPDZ BASELINE DONE!"
