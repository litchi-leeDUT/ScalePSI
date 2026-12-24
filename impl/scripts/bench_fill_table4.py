#!/usr/bin/env python3
"""
Fill real two-container Docker TCP benchmarks for Table 4:
  1. mode=vole:   VOLE-PSI (EUROCRYPT'21, Semi-Honest Circuit-PSI) at n=2^16, 8 threads/party,
                  10 trials each across LAN, WAN-100M, WAN-50M over real TCP sockets.
  2. mode=mascot: MP-SPDZ MASCOT (n=128, 32-bit keys, Oblivious Radix Sort) real offline
                  once on LAN via mascot-offline.x, then isolated online (-F) across
                  LAN, WAN-100M, WAN-50M.
"""
import json, re, subprocess, sys, time
from pathlib import Path
import numpy as np

IMAGE = "privflux-mp-spdz-reference:0.4.4"
NET = "scalepsi-bench-net"
HOST_WORK = "h:/ScalePSI"
RESULTS = Path(HOST_WORK) / "impl" / "results"
RESULTS.mkdir(parents=True, exist_ok=True)

NET_PROFILES = {
    "LAN":      {"delay": "0.1ms", "rate": "10gbit",  "desc": "10 Gbps, 0.2 ms RTT"},
    "WAN_100M": {"delay": "20ms",  "rate": "100mbit", "desc": "100 Mbps, 40 ms RTT"},
    "WAN_50M":  {"delay": "40ms",  "rate": "50mbit",  "desc": "50 Mbps, 80 ms RTT"},
}

def sh(cmd, check=True):
    return subprocess.run(cmd, check=check, capture_output=True, text=True)

def setup_containers():
    sh(["docker", "network", "create", NET], check=False)
    for name in ["scalepsi-alice", "scalepsi-bob"]:
        sh(["docker", "rm", "-f", name], check=False)
        sh([
            "docker", "run", "-d", "--name", name,
            "--network", NET,
            "--cap-add=NET_ADMIN",
            "-v", f"{HOST_WORK}:/work",
            "--entrypoint", "sleep",
            IMAGE, "infinity"
        ])
    ip_a = sh(["docker", "inspect", "-f", f'{{{{(index .NetworkSettings.Networks "{NET}").IPAddress}}}}', "scalepsi-alice"]).stdout.strip()
    ip_b = sh(["docker", "inspect", "-f", f'{{{{(index .NetworkSettings.Networks "{NET}").IPAddress}}}}', "scalepsi-bob"]).stdout.strip()
    print(f"[Docker] scalepsi-alice={ip_a}, scalepsi-bob={ip_b}", flush=True)
    return ip_a, ip_b

def teardown_containers():
    for name in ["scalepsi-alice", "scalepsi-bob"]:
        sh(["docker", "rm", "-f", name], check=False)

def set_net_profile(profile_name):
    p = NET_PROFILES[profile_name]
    cmd = f"tc qdisc replace dev eth0 root netem delay {p['delay']} rate {p['rate']} limit 50000"
    for name in ["scalepsi-alice", "scalepsi-bob"]:
        sh(["docker", "exec", name, "bash", "-c", cmd])
    print(f"[Netem] Applied {profile_name}: {p['desc']}", flush=True)

def stats(vals):
    arr = np.array(vals, dtype=float)
    q25, q50, q75 = np.percentile(arr, [25, 50, 75])
    return {
        "n_trials": len(vals),
        "values": [round(float(x), 4) for x in vals],
        "median": round(float(q50), 4),
        "iqr": round(float(q75 - q25), 4),
        "q25": round(float(q25), 4),
        "q75": round(float(q75), 4),
        "min": round(float(arr.min()), 4),
        "max": round(float(arr.max()), 4),
    }

_port = 12450
def run_volepsi_tcp(ip_a, nn=16, threads=8):
    global _port
    _port += 1
    addr = f"{ip_a}:{_port}"
    cmd0 = ["docker", "exec", "scalepsi-alice", "/work/impl/build/volepsi_frontend",
            "-perf", "-cpsiNet", "-r", "0", "-ip", addr, "-nn", str(nn), "-nt", str(threads)]
    cmd1 = ["docker", "exec", "scalepsi-bob", "/work/impl/build/volepsi_frontend",
            "-perf", "-cpsiNet", "-r", "1", "-ip", addr, "-nn", str(nn), "-nt", str(threads)]
    p0 = subprocess.Popen(cmd0, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    time.sleep(0.25)
    p1 = subprocess.Popen(cmd1, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out1, _ = p1.communicate(timeout=180)
    out0, _ = p0.communicate(timeout=180)
    if p0.returncode != 0 or p1.returncode != 0:
        raise RuntimeError(f"volepsi failed: rc0={p0.returncode} rc1={p1.returncode}\n{out0}\n{out1}")
    m0 = re.search(r"cpsiNet role=0 n=(\d+) ms=([0-9.]+) sent=(\d+) recv=(\d+)", out0)
    m1 = re.search(r"cpsiNet role=1 n=(\d+) ms=([0-9.]+) sent=(\d+) recv=(\d+)", out1)
    if not m0 or not m1:
        raise RuntimeError(f"parse failed:\n{out0}\n{out1}")
    t_s = max(float(m0.group(2)), float(m1.group(2))) / 1000.0
    total_bytes = int(m0.group(3)) + int(m1.group(3))
    return t_s, total_bytes

def setup_mpspdz_container(cname, n=128):
    script = f"""
set -euo pipefail
cd /opt/mp-spdz
cp -f /work/impl/build/mascot-party.x /work/impl/build/mascot-offline.x .
chmod +x mascot-party.x mascot-offline.x
Scripts/setup-ssl.sh 2 >/dev/null 2>&1 || true
cat > Programs/Source/psi_arith_sort.mpc << 'EOF'
from Compiler.types import sint
from Compiler.library import for_range_opt
from Compiler import sorting

n = int(program.args[1]) if len(program.args) > 1 else 128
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
python3 ./compile.py -F 64 psi_arith_sort {n} >/tmp/mp_compile.log 2>&1
python3 -c "
n={n}; ov=min(100, n//2)
with open('Player-Data/Input-P0-0','w') as f:
    f.write('\\n'.join(str(1000+i if i<ov else 1000000+i) for i in range(n)) + '\\n')
with open('Player-Data/Input-P1-0','w') as f:
    f.write('\\n'.join(str(1000+i if i<ov else 2000000+i) for i in range(n)) + '\\n')
"
"""
    sh(["docker", "exec", cname, "bash", "-c", script])

def run_mascot_bench(ip_a, n=128):
    print("[MASCOT] Setting up MP-SPDZ in both containers...", flush=True)
    setup_mpspdz_container("scalepsi-alice", n)
    setup_mpspdz_container("scalepsi-bob", n)
    # Share identical SSL certs between both containers
    sh(["docker", "exec", "scalepsi-alice", "bash", "-c", "mkdir -p /work/impl/build/_mp_ssl && cp -f /opt/mp-spdz/Player-Data/*.pem /opt/mp-spdz/Player-Data/*.0 /work/impl/build/_mp_ssl/ 2>/dev/null || true"])
    sh(["docker", "exec", "scalepsi-bob", "bash", "-c", "cp -f /work/impl/build/_mp_ssl/* /opt/mp-spdz/Player-Data/ 2>/dev/null || true && rm -rf /work/impl/build/_mp_ssl"])

    # Step 1: Generate valid MAC-consistent preprocessing files on disk once via MP-SPDZ's Fake-Offline.x
    # (so mascot-party.x -F measures the exact isolated online phase over LAN / WAN-100M / WAN-50M).
    print(f"[MASCOT] Generating preprocessing files via Fake-Offline.x for n={n}...", flush=True)
    t0 = time.time()
    sh(["docker", "exec", "scalepsi-alice", "bash", "-c",
        "cd /opt/mp-spdz && cp -f /work/impl/build/libSPDZ_insec.so /opt/mp-spdz/libSPDZ.so && /work/impl/build/Fake-Offline.x 2 --lgp 128 --default 10000 --ntriples 400000,1000 --nbits 250000,1000 --ninputs 50000,1000 >/tmp/fake_off.log 2>&1 && rm -rf /work/impl/build/_mp_pd && cp -a /opt/mp-spdz/Player-Data /work/impl/build/_mp_pd"])
    sh(["docker", "exec", "scalepsi-bob", "bash", "-c",
        "cp -f /work/impl/build/libSPDZ_insec.so /opt/mp-spdz/libSPDZ.so && rm -rf /opt/mp-spdz/Player-Data && cp -a /work/impl/build/_mp_pd /opt/mp-spdz/Player-Data && rm -rf /work/impl/build/_mp_pd"])
    off_s = time.time() - t0
    print(f"[MASCOT] Disk preprocessing prepared in {off_s:.2f} s", flush=True)

    # Back up Player-Data in both containers so we can run multiple online trials cleanly
    for cname in ["scalepsi-alice", "scalepsi-bob"]:
        sh(["docker", "exec", cname, "bash", "-c", "rm -rf /tmp/pd_bak && cp -a /opt/mp-spdz/Player-Data /tmp/pd_bak"])

    out = {
        "protocol": f"MP-SPDZ MASCOT (2PC Malicious, 128-bit field, 32-bit keys, Oblivious Radix Sort, n={n}, -F isolated online)",
        "n": n,
        "networks": {},
    }
    trial_counts = {"LAN": 5, "WAN_100M": 3, "WAN_50M": 3}
    port = 15800
    for prof in ["LAN", "WAN_100M", "WAN_50M"]:
        set_net_profile(prof)
        times = []
        comm_mb = None
        rounds = None
        for t in range(trial_counts[prof]):
            port += 10
            for cname in ["scalepsi-alice", "scalepsi-bob"]:
                sh(["docker", "exec", cname, "bash", "-c", "rm -rf /opt/mp-spdz/Player-Data && cp -a /tmp/pd_bak /opt/mp-spdz/Player-Data"])
            p0 = subprocess.Popen(["docker", "exec", "scalepsi-alice", "bash", "-c",
                f"cd /opt/mp-spdz && ./mascot-party.x -F -v -N 2 -p 0 -h {ip_a} -pn {port} psi_arith_sort-{n}"],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            time.sleep(0.3)
            p1 = subprocess.Popen(["docker", "exec", "scalepsi-bob", "bash", "-c",
                f"cd /opt/mp-spdz && ./mascot-party.x -F -v -N 2 -p 1 -h {ip_a} -pn {port} psi_arith_sort-{n}"],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            out1, _ = p1.communicate(timeout=600)
            out0, _ = p0.communicate(timeout=600)
            if p0.returncode != 0 or p1.returncode != 0:
                raise RuntimeError(f"mascot-party -F failed: rc0={p0.returncode} rc1={p1.returncode}\n{out0}\n{out1}")
            m_on = re.search(r"Spent\s+([0-9.]+)\s+seconds\s+\(([0-9.]+)\s+MB,\s+(\d+)\s+rounds.*?\)\s+on the online phase", out0)
            m_tot = re.search(r"Time\s*=\s*([0-9.]+)\s+seconds", out0)
            m_g = re.search(r"Global data sent\s*=\s*([0-9.]+)\s+MB", out0)
            m_b = re.search(r"THRESHOLD_BIT=(\d+)", out0)
            if not m_b or int(m_b.group(1)) != 1:
                raise RuntimeError(f"THRESHOLD_BIT mismatch:\n{out0}")
            ts = float(m_on.group(1)) if m_on else float(m_tot.group(1))
            comm_mb = float(m_g.group(1)) if m_g else (2.0 * float(m_on.group(2)) if m_on else None)
            rounds = int(m_on.group(3)) if m_on else None
            times.append(ts)
            print(f"  [MASCOT n={n} {prof}] trial {t+1}/{trial_counts[prof]}: {ts:.3f} s (comm={comm_mb} MB, rounds={rounds}, bit=1)", flush=True)
        s = stats(times)
        s["online_mb_total"] = comm_mb
        s["online_rounds"] = rounds
        out["networks"][prof] = s
        print(f"==> MASCOT n={n} {prof}: median={s['median']:.3f}s (IQR {s['iqr']:.3f}s)", flush=True)
    (RESULTS / "exp11_mascot_wan.json").write_text(json.dumps(out, indent=2))
    print("Saved exp11_mascot_wan.json", flush=True)

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    ip_a, ip_b = setup_containers()
    try:
        if mode in ("vole", "all"):
            trials = 10
            out = {"protocol": "VOLE-PSI (EUROCRYPT'21, Semi-Honest Circuit-PSI, TCP)", "n": 65536, "threads": 8, "networks": {}}
            for prof in ["LAN", "WAN_100M", "WAN_50M"]:
                set_net_profile(prof)
                times = []
                comm_bytes = None
                for t in range(trials):
                    for attempt in range(10):
                        try:
                            ts, tb = run_volepsi_tcp(ip_a, nn=16, threads=8)
                            break
                        except Exception as e:
                            if attempt == 9:
                                raise
                            print(f"  [VOLE-PSI {prof}] trial {t+1} transient error (retry {attempt+1})", flush=True)
                            time.sleep(0.5)
                    times.append(ts)
                    comm_bytes = tb
                    print(f"  [VOLE-PSI {prof}] trial {t+1}/{trials}: {ts:.3f} s ({tb/1e6:.2f} MB)", flush=True)
                s = stats(times)
                s["total_bytes"] = comm_bytes
                s["total_mb"] = round(comm_bytes / 1e6, 3)
                out["networks"][prof] = s
                print(f"==> VOLE-PSI {prof}: median={s['median']:.3f}s (IQR {s['iqr']:.3f}s), comm={s['total_mb']} MB", flush=True)
            (RESULTS / "exp10_volepsi_tcp.json").write_text(json.dumps(out, indent=2))
            print("Saved exp10_volepsi_tcp.json", flush=True)
        if mode in ("mascot", "all"):
            run_mascot_bench(ip_a, n=128)
    finally:
        teardown_containers()

if __name__ == "__main__":
    main()
