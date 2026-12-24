#!/usr/bin/env bash
set -euo pipefail
apt-get update -qq
apt-get install -y -qq nasm ninja-build autoconf automake libtool m4 pkg-config curl git python3

BAZEL_BIN="/work/impl/build/bazel-6.5.0"
if [ ! -x "$BAZEL_BIN" ]; then
  curl -fL --retry 10 --retry-delay 2 -C - \
    https://github.com/bazelbuild/bazel/releases/download/6.5.0/bazel-6.5.0-linux-x86_64 \
    -o "$BAZEL_BIN"
  chmod +x "$BAZEL_BIN"
fi

rm -rf /tmp/McPSI
cp -r /work/impl/baselines/McPSI /tmp/McPSI
cd /tmp/McPSI

# Pre-declare com_github_libsodium using the official archive mirror BEFORE yacl_deps()
# (upstream download.libsodium.org moved 1.0.18 into /old/ causing 404)
python3 -c '
p = "/tmp/McPSI/bazel/repositories.bzl"
s = open(p).read()
patch = """
def _libsodium_override():
    maybe(
        http_archive,
        name = "com_github_libsodium",
        sha256 = "6f504490b342a4f8a4c4a02fc9b866cbef8622d5df4e5452b46be121e46636c1",
        strip_prefix = "libsodium-1.0.18",
        build_file = "@yacl//bazel:libsodium.BUILD",
        urls = [
            "https://download.libsodium.org/libsodium/releases/old/libsodium-1.0.18.tar.gz",
            "https://github.com/jedisct1/libsodium/releases/download/1.0.18-RELEASE/libsodium-1.0.18.tar.gz",
        ],
    )
"""
if "_libsodium_override" not in s:
    s = s.replace("def mcpsi_deps():", patch + "\ndef mcpsi_deps():")
    s = s.replace("    _yacl()", "    _yacl()\n    _libsodium_override()")
    open(p, "w").write(s)
'

echo "[McPSI] Building //mcpsi/example:mc_psi with persistent Bazel volume..."
"$BAZEL_BIN" build -c opt --jobs=8 --verbose_failures //mcpsi/example:mc_psi
cp -f bazel-bin/mcpsi/example/mc_psi /work/impl/build/mc_psi
chmod +x /work/impl/build/mc_psi
ls -la /work/impl/build/mc_psi
echo "[McPSI] Built /work/impl/build/mc_psi successfully!"
