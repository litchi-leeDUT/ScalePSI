#!/usr/bin/env bash
set -euo pipefail
apt-get update -qq
apt-get install -y -qq autoconf automake libtool m4 pkg-config libboost-all-dev

cd /work/impl/baselines/volepsi
# Use system Boost (already installed in Ubuntu 24.04) so it doesn't download 120MB boost_1_86_0.tar.bz2!
cmake -S . -B out/build/linux \
  -DVOLE_PSI_NO_SYSTEM_PATH=false \
  -DVOLE_PSI_ENABLE_BOOST=ON \
  -DVOLE_PSI_ENABLE_CPSI=ON \
  -DVOLE_PSI_ENABLE_GMW=ON \
  -DVOLE_PSI_ENABLE_OPPRF=ON \
  -DVOLE_PSI_ENABLE_SSE=ON \
  -DFETCH_AUTO=ON \
  -DFETCH_BOOST=OFF \
  -DCMAKE_BUILD_TYPE=Release \
  -DPARALLEL_FETCH=8
cmake --build out/build/linux --parallel 8
cp -f out/build/linux/frontend/frontend /work/impl/build/volepsi_frontend
chmod +x /work/impl/build/volepsi_frontend
ls -la /work/impl/build/volepsi_frontend
echo "[VOLE-PSI] Build succeeded!"
