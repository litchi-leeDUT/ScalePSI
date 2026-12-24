#!/usr/bin/env python3
"""
Re-benchmark ScalePSI after Cantor Additive FFT + BLS Transposed Evaluation +
Async Stage 4-5 + Zero-Copy Stage 7 optimizations.
Updates:
  - exp8_stats_10trials.json (ScalePSI 10-trial LAN/WAN-100M/WAN-50M; keeps McPSI intact)
  - exp1b_online_net_65536.json (parallel 40-rd + serialized 68-rd WAN-50M)
  - exp2_scaling.json (updates WAN-100M online rows for n=2^10, 2^12, 2^14)
  - exp6_threads.json (1, 2, 4, 8 threads LAN at n=2^16)
  - exp4_cardinality_downstream.json (cardinality invariance + downstream LAN/WAN-100M)
  - exp1a_full_e2e_65536.json (single unified full 8-stage zero-dealer E2E at n=2^16)
"""
import json, subprocess, time
from pathlib import Path
import numpy as np

IMAGE = "privflux-mp-spdz-reference:0.4.4"
NET = "scalepsi-bench-net"
HOST_WORK = "h:/ScalePSI"
RESULTS = Path(HOST_WORK) / "impl" / "results"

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
            "--network", NET, "--cap-add=NET_ADMIN",
            "-v", f"{HOST_WORK}:/work", "--entrypoint", "sleep",
            IMAGE, "infinity"
        ])
    ip_a = sh(["docker", "inspect", "-f", f'{{{{(index .NetworkSettings.Networks "{NET}").IPAddress}}}}', "scalepsi-alice"]).stdout.strip()
    print(f"[Docker] scalepsi-alice={ip_a}", flush=True)
    return ip_a

def teardown_containers():
    for name in ["scalepsi-alice", "scalepsi-bob"]:
        sh(["docker", "rm", "-f", name], check=False)

def set_net_profile(prof):
    p = NET_PROFILES[prof]
    cmd = f"tc qdisc replace dev eth0 root netem delay {p['delay']} rate {p['rate']} limit 50000"
    for name in ["scalepsi-alice", "scalepsi-bob"]:
        sh(["docker", "exec", name, "bash", "-c", cmd])
    print(f"[Netem] Applied {prof}: {p['desc']}", flush=True)

_port = 19300
def run_scalepsi(ip_a, n=65536, mode="online-only", schedule="parallel", threads=8, overlap=128, downstream="none", timeout=600):
    global _port
    _port += 1
    port = _port
    common = ["--host", ip_a, "--port", str(port), "--n", str(n), "--mode", mode,
              "--schedule", schedule, "--threads", str(threads),
              "--overlap", str(overlap), "--downstream", downstream]
    p0 = subprocess.Popen(["docker", "exec", "scalepsi-alice", "/work/impl/build/scalepsi", "--role", "A"] + common,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    time.sleep(0.15)
    p1 = subprocess.Popen(["docker", "exec", "scalepsi-bob", "/work/impl/build/scalepsi", "--role", "B"] + common,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out1, _ = p1.communicate(timeout=timeout)
    out0, _ = p0.communicate(timeout=timeout)
    if p0.returncode != 0 or p1.returncode != 0:
        raise RuntimeError(f"scalepsi failed rc0={p0.returncode} rc1={p1.returncode}\n{out0}\n{out1}")
    ja = json.loads(out0[out0.index("{"):out0.rindex("}")+1])
    jb = json.loads(out1[out1.index("{"):out1.rindex("}")+1])
    assert ja["verified"] and jb["verified"] and not ja["aborted"] and not jb["aborted"]
    return {"alice": ja, "bob": jb}

def stats_ms(vals):
    arr = np.array(vals, dtype=float)
    q25, q50, q75 = np.percentile(arr, [25, 50, 75])
    return {
        "n_trials": len(vals),
        "values": [round(float(x), 3) for x in vals],
        "median": round(float(q50), 3),
        "iqr": round(float(q75 - q25), 3),
        "q25": round(float(q25), 3),
        "q75": round(float(q75), 3),
        "min": round(float(arr.min()), 3),
        "max": round(float(arr.max()), 3),
        "mean": round(float(arr.mean()), 3),
        "std": round(float(arr.std(ddof=1)), 3) if len(vals) > 1 else 0.0,
    }

def main():
    ip_a = setup_containers()
    try:
        # 1. 10-trial ScalePSI online across LAN, WAN-100M, WAN-50M
        e8 = json.loads((RESULTS / "exp8_stats_10trials.json").read_text())
        e1b = []
        for prof in ["LAN", "WAN_100M", "WAN_50M"]:
            set_net_profile(prof)
            vals = []
            last_res = None
            for t in range(10):
                r = run_scalepsi(ip_a, n=65536, mode="online-only", schedule="parallel", threads=8)
                ms = max(r["alice"]["online_ms"], r["bob"]["online_ms"])
                vals.append(ms)
                last_res = r
                print(f"  [ScalePSI {prof}] trial {t+1}/10: {ms:.1f} ms", flush=True)
            s = stats_ms(vals)
            s["online_bytes"] = last_res["alice"]["online_sent_bytes"] + last_res["alice"]["online_recv_bytes"]
            s["online_rounds"] = last_res["alice"]["online_rounds"]
            e8["scalepsi"][prof] = s
            print(f"==> ScalePSI {prof}: median={s['median']/1000:.3f}s (IQR {s['iqr']/1000:.3f}s)", flush=True)
            e1b.append({
                "network": prof, "schedule": "parallel",
                "median_online_ms": s["median"],
                "online_bytes": s["online_bytes"],
                "online_rounds": s["online_rounds"],
                "trials_ms": s["values"],
                "sample": last_res,
            })
        # Also 3-trial serialized 68-round on WAN-50M for Abl-3
        set_net_profile("WAN_50M")
        ser_vals = []
        ser_last = None
        for t in range(3):
            r = run_scalepsi(ip_a, n=65536, mode="online-only", schedule="serialized", threads=8)
            ms = max(r["alice"]["online_ms"], r["bob"]["online_ms"])
            ser_vals.append(ms)
            ser_last = r
            print(f"  [ScalePSI WAN_50M serialized] trial {t+1}/3: {ms:.1f} ms", flush=True)
        e1b.append({
            "network": "WAN_50M", "schedule": "serialized",
            "median_online_ms": round(float(np.median(ser_vals)), 3),
            "online_bytes": ser_last["alice"]["online_sent_bytes"] + ser_last["alice"]["online_recv_bytes"],
            "online_rounds": ser_last["alice"]["online_rounds"],
            "trials_ms": [round(float(x), 3) for x in ser_vals],
            "sample": ser_last,
        })
        (RESULTS / "exp8_stats_10trials.json").write_text(json.dumps(e8, indent=2))
        (RESULTS / "exp1b_online_net_65536.json").write_text(json.dumps(e1b, indent=2))
        print("[Saved] exp8_stats_10trials.json & exp1b_online_net_65536.json", flush=True)

        # 2. Multi-scale WAN-100M online (n=2^10, 2^12, 2^14) -> update exp2_scaling.json
        e2 = json.loads((RESULTS / "exp2_scaling.json").read_text())
        set_net_profile("WAN_100M")
        for row in e2:
            if row.get("network") == "WAN_100M":
                n_val = row["n"]
                trials = []
                last = None
                for t in range(3):
                    r = run_scalepsi(ip_a, n=n_val, mode="online-only", schedule="parallel", threads=8, overlap=min(128, n_val//4))
                    trials.append(max(r["alice"]["online_ms"], r["bob"]["online_ms"]))
                    last = r
                med = round(float(np.median(trials)), 3)
                row["median_online_ms"] = med
                row["trials_ms"] = [round(float(x), 3) for x in trials]
                row["result"] = last
                print(f"  [Scaling WAN_100M] n={n_val}: median={med:.1f} ms", flush=True)
        (RESULTS / "exp2_scaling.json").write_text(json.dumps(e2, indent=2))
        print("[Saved] exp2_scaling.json", flush=True)

        # 3. Thread scaling (1, 2, 4, 8 threads LAN at n=2^16)
        set_net_profile("LAN")
        e6 = []
        for th in [1, 2, 4, 8]:
            trials = []
            last = None
            for t in range(3):
                r = run_scalepsi(ip_a, n=65536, mode="online-only", schedule="parallel", threads=th)
                trials.append(max(r["alice"]["online_ms"], r["bob"]["online_ms"]))
                last = r
            med = round(float(np.median(trials)), 3)
            e6.append({"threads": th, "median_online_ms": med, "trials_ms": [round(float(x), 3) for x in trials], "sample": last})
            print(f"  [Threads LAN] T={th}: median={med:.1f} ms", flush=True)
        (RESULTS / "exp6_threads.json").write_text(json.dumps(e6, indent=2))
        print("[Saved] exp6_threads.json", flush=True)

        # 4. Cardinality invariance & downstream circuits (LAN + WAN-100M)
        e4 = {"invariance_lan": [], "downstream_lan": [], "downstream_wan100": []}
        set_net_profile("LAN")
        for ov in [0, 1, 99, 100, 1024, 32768, 65536]:
            r = run_scalepsi(ip_a, n=65536, mode="online-only", schedule="parallel", threads=8, overlap=ov)
            e4["invariance_lan"].append({
                "overlap": ov,
                "online_ms": max(r["alice"]["online_ms"], r["bob"]["online_ms"]),
                "online_bytes": r["alice"]["online_sent_bytes"] + r["alice"]["online_recv_bytes"],
                "online_rounds": r["alice"]["online_rounds"],
                "verified": r["alice"]["verified"] and r["bob"]["verified"],
            })
        for ov, ds in [(99, "threshold"), (100, "threshold"), (128, "sum")]:
            r = run_scalepsi(ip_a, n=65536, mode="online-only", schedule="parallel", threads=8, overlap=ov, downstream=ds)
            e4["downstream_lan"].append({"overlap": ov, "downstream": ds, "alice": r["alice"], "bob": r["bob"]})
        set_net_profile("WAN_100M")
        for ov, ds in [(99, "threshold"), (100, "threshold"), (128, "sum")]:
            r = run_scalepsi(ip_a, n=65536, mode="online-only", schedule="parallel", threads=8, overlap=ov, downstream=ds)
            e4["downstream_wan100"].append({"overlap": ov, "downstream": ds, "alice": r["alice"], "bob": r["bob"]})
        (RESULTS / "exp4_cardinality_downstream.json").write_text(json.dumps(e4, indent=2))
        print("[Saved] exp4_cardinality_downstream.json", flush=True)

        # 5. Unified Full 8-Stage Zero-Dealer E2E at n=2^16 on LAN
        set_net_profile("LAN")
        print("[Full E2E] Running unified 8-stage zero-dealer at n=65536 on LAN...", flush=True)
        r_full = run_scalepsi(ip_a, n=65536, mode="full", schedule="parallel", threads=8, overlap=128, downstream="threshold", timeout=600)
        (RESULTS / "exp1a_full_e2e_65536.json").write_text(json.dumps(r_full, indent=2))
        print(f"==> Full E2E: offline={r_full['alice']['offline_ms']/1000:.2f}s, online={r_full['alice']['online_ms']/1000:.2f}s, ds={r_full['alice']['downstream']['ms']:.1f}ms, RSS={r_full['alice']['peak_rss_mb']/1024:.2f}/{r_full['bob']['peak_rss_mb']/1024:.2f} GB", flush=True)
    finally:
        teardown_containers()

if __name__ == "__main__":
    main()
