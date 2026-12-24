#!/usr/bin/env bash
cd /work/impl
make || exit 1

echo "=== Test 1: Full 8-stage end-to-end (n=1024, overlap=137, downstream=threshold) ==="
./build/scalepsi --role alice --port 19101 --n 1024 --overlap 137 --mode full --downstream threshold --threshold 100 --threads 8 --json-out /tmp/a1.json >/tmp/a1.log 2>&1 &
PIDA=$!
sleep 0.1
./build/scalepsi --role bob --host 127.0.0.1 --port 19101 --n 1024 --overlap 137 --mode full --downstream threshold --threshold 100 --threads 8 --json-out /tmp/b1.json >/tmp/b1.log 2>&1
RC_B=$?
wait $PIDA
RC_A=$?
echo "RC_A=$RC_A RC_B=$RC_B"
echo "--- ALICE ---"
cat /tmp/a1.log
echo "--- BOB ---"
cat /tmp/b1.log

echo "=== Test 2: Canonical n=65536 online-only + downstream threshold ==="
./build/scalepsi --role alice --port 19102 --n 65536 --overlap 128 --mode online-only --downstream threshold --threshold 100 --threads 8 --json-out /tmp/a2.json >/tmp/a2.log 2>&1 &
PIDA=$!
sleep 0.1
./build/scalepsi --role bob --host 127.0.0.1 --port 19102 --n 65536 --overlap 128 --mode online-only --downstream threshold --threshold 100 --threads 8 --json-out /tmp/b2.json >/tmp/b2.log 2>&1
RC_B2=$?
wait $PIDA
RC_A2=$?
echo "RC_A2=$RC_A2 RC_B2=$RC_B2"
echo "--- ALICE (65536 online) ---"
cat /tmp/a2.log
