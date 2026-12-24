#!/usr/bin/env bash
set -euo pipefail
cd /opt/mp-spdz
echo "MY_CFLAGS += -DINSECURE" >> CONFIG.mine
rm -f Tools/benchmarking.o Utils/Fake-Offline.o
make -j8 Fake-Offline.x
cp -f Fake-Offline.x /work/impl/build/Fake-Offline.x
cp -f libSPDZ.so /work/impl/build/libSPDZ_insec.so
chmod +x /work/impl/build/Fake-Offline.x
echo "=== BUILT OK ==="
LD_PRELOAD=/work/impl/build/libSPDZ_insec.so /work/impl/build/Fake-Offline.x --help 2>&1 | head -n 30 || true
