#!/usr/bin/env bash
set -euo pipefail
echo "=== SMOKE TEST 1: VOLE-PSI CPSI (n=2^10, 4 threads) ==="
/work/impl/build/volepsi_frontend -perf -cpsi -nn 10 -nt 4 -v

echo ""
echo "=== SMOKE TEST 2: McPSI (n=1024, CR=1, cache=1, socket mode=1, 4 threads) ==="
/work/impl/build/mc_psi --mode 1 --rank 0 --parties 127.0.0.1:39530,127.0.0.1:39531 --set0 1024 --set1 1024 --interset 128 --CR 1 --cache 1 --thread 4 >/tmp/mc0.log 2>&1 &
P0=$!
/work/impl/build/mc_psi --mode 1 --rank 1 --parties 127.0.0.1:39530,127.0.0.1:39531 --set0 1024 --set1 1024 --interset 128 --CR 1 --cache 1 --thread 4 >/tmp/mc1.log 2>&1
wait $P0
echo "--- McPSI P0 ---"
cat /tmp/mc0.log
echo "--- McPSI P1 ---"
cat /tmp/mc1.log
