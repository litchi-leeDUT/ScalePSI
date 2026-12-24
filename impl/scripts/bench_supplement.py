#!/usr/bin/env python3
"""
Supplementary CCS Rigor Experiments:
  1. 10-trial statistical sweeps (Median, Q25, Q75, IQR, Mean, Std) at n=2^16
     for both ScalePSI and McPSI across LAN, WAN-100M, and WAN-50M.
  2. Exact Peak RSS (ru_maxrss) of McPSI (--CR 1 --cache 1) across n in {1024, 4096, 16384}.
  3. Unified full 8-stage zero-dealer ScalePSI end-to-end run at n=2^16 (LAN)
     with the optimized fused-pair SubproductTree + downstream threshold circuit.
"""
import json, math, re, subprocess, sys, time
from pathlib import Path
from statistics import median, mean, stdev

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

def summarize_stats(vals):
    s = sorted(vals)
    n = len(s)
    def pct(p):
        idx = p * (n - 1)
        lo = int(math.floor(idx))
        hi = int(math.ceil(idx))
        return s[lo] + (idx - lo) * (s[hi] - s[lo])
    q25, q50, q75 = pct(0.25), pct(0.50), pct(0.75)
    return {
        "n_trials": n,
        "median": round(q50, 2),
        "q25": round(q25, 2),
        "q75": round(q75, 2),
        "iqr": round(q75 - q25, 2),
        "mean": round(mean(s), 2),
        "std": round(stdev(s), 2) if n > 1 else 0.0,
        "min": round(s[0], 2),
        "max": round(s[-1], 2),
        "raw_ms": [round(x, 2) for x in vals],
    }

_port_ctr = 26000
def run_scalepsi(ip_a, n=65536, mode="online-only", sched="parallel", downstream="none", threshold=100, threads=8, timeout=900):
    global _port_ctr
    _port_ctr += 1
    port = _port_ctr
    common = ["--n", str(n), "--overlap", "128", "--mode", mode, "--schedule", sched,
              "--downstream", downstream, "--threshold", str(threshold), "--threads", str(threads)]
    cmd_a = ["docker", "exec", "scalepsi-alice", "/work/impl/build/scalepsi", "--role", "alice", "--port", str(port)] + common
    cmd_b = ["docker", "exec", "scalepsi-bob",   "/work/impl/build/scalepsi", "--role", "bob", "--host", ip_a, "--port", str(port)] + common
    pa = subprocess.Popen(cmd_a, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    time.sleep(0.15)
    pb = subprocess.Popen(cmd_b, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    out_b, err_b = pb.communicate(timeout=timeout)
    out_a, err_a = pa.communicate(timeout=timeout)
    if pa.returncode != 0 or pb.returncode != 0:
        raise RuntimeError(f"ScalePSI failed: rcA={pa.returncode} rcB={pb.returncode}\n{err_a}\n{err_b}")
    ja, jb = json.loads(out_a), json.loads(out_b)
    assert ja["verified"] and jb["verified"] and not ja["aborted"] and not jb["aborted"]
    return {"alice": ja, "bob": jb}

def parse_mcpsi_log(txt):
    out = {}
    for phase in ["setup", "offline", "online"]:
        tm = re.search(rf"\(TIMER\)\s+{phase}\s+need\s+([0-9.]+)\s+ms", txt)
        cm = re.search(rf"\(COMM\)\s+{phase}\s+send bytes:\s+(\d+)\s+\([^)]+\)\s+&&\s+send actions:\s+(\d+)\s+&&\s+recv bytes:\s+(\d+)\s+\([^)]+\)\s+&&\s+recv actions:\s+(\d+)", txt)
        if tm or cm:
            out[phase] = {
                "ms": float(tm.group(1)) if tm else 0.0,
                "sent_bytes": int(cm.group(1)) if cm else 0,
                "recv_bytes": int(cm.group(3)) if cm else 0,
            }
    rm = re.search(r"PEAK_RSS_KB=(\d+)", txt)
    out["peak_rss_mb"] = round(int(rm.group(1)) / 1024.0, 2) if rm else None
    return out

_mc_port = 41000
def run_mcpsi_with_rss(ip_a, ip_b, n, cr=0, cache=1, threads=8, timeout=600):
    global _mc_port
    _mc_port += 2
    p0, p1 = _mc_port, _mc_port + 1
    parties = f"{ip_a}:{p0},{ip_b}:{p1}"
    inter = min(128, n // 4)
    py_wrap = (
        "import resource, subprocess, sys; "
        "p = subprocess.run(sys.argv[1:]); "
        "r = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss; "
        "print(f'PEAK_RSS_KB={r}', flush=True); "
        "sys.exit(p.returncode)"
    )
    args = ["/work/impl/build/mc_psi", "--mode", "1", "--parties", parties,
            "--set0", str(n), "--set1", str(n), "--interset", str(inter),
            "--CR", str(cr), "--cache", str(cache), "--thread", str(threads)]
    cmd0 = ["docker", "exec", "scalepsi-alice", "python3", "-c", py_wrap] + args + ["--rank", "0"]
    cmd1 = ["docker", "exec", "scalepsi-bob",   "python3", "-c", py_wrap] + args + ["--rank", "1"]
    proc0 = subprocess.Popen(cmd0, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    proc1 = subprocess.Popen(cmd1, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out1, _ = proc1.communicate(timeout=timeout)
    out0, _ = proc0.communicate(timeout=timeout)
    if proc0.returncode != 0 or proc1.returncode != 0:
        return {"failed": True, "rc0": proc0.returncode, "rc1": proc1.returncode}
    return {"failed": False, "p0": parse_mcpsi_log(out0), "p1": parse_mcpsi_log(out1)}

def main():
    ip_a, ip_b = setup_containers()
    try:
        # =====================================================================
        # 1. 10-Trial Statistical Sweeps at n=65536 (ScalePSI vs McPSI)
        # =====================================================================
        stats_out = {"n": 65536, "threads": 8, "scalepsi": {}, "mcpsi": {}}
        stats_file = RESULTS / "exp8_stats_10trials.json"
        for prof in ["LAN", "WAN_100M", "WAN_50M"]:
            set_net_profile(prof)
            sp_vals = []
            sp_bytes = 0
            for t in range(10):
                r = run_scalepsi(ip_a, n=65536, mode="online-only", sched="parallel", threads=8)
                ms = max(r["alice"]["online_ms"], r["bob"]["online_ms"])
                sp_bytes = r["alice"]["online_sent_bytes"] + r["alice"]["online_recv_bytes"]
                sp_vals.append(ms)
                print(f"[10T-ScalePSI {prof}] t={t+1}/10: {ms:.1f}ms (bytes={sp_bytes})", flush=True)
            stats_out["scalepsi"][prof] = summarize_stats(sp_vals)
            stats_out["scalepsi"][prof]["online_bytes"] = sp_bytes
            stats_file.write_text(json.dumps(stats_out, indent=2))

            mc_vals = []
            mc_bytes = 0
            for t in range(10):
                r = run_mcpsi_with_rss(ip_a, ip_b, n=65536, cr=0, cache=1, threads=8, timeout=300)
                assert not r["failed"], f"McPSI failed in 10T {prof}: {r}"
                ms = max(r["p0"]["online"]["ms"], r["p1"]["online"]["ms"])
                mc_bytes = r["p0"]["online"]["sent_bytes"] + r["p0"]["online"]["recv_bytes"]
                mc_vals.append(ms)
                print(f"[10T-McPSI    {prof}] t={t+1}/10: {ms:.1f}ms (bytes={mc_bytes})", flush=True)
            stats_out["mcpsi"][prof] = summarize_stats(mc_vals)
            stats_out["mcpsi"][prof]["online_bytes"] = mc_bytes
            stats_file.write_text(json.dumps(stats_out, indent=2))

        print("[Summary 10T]", json.dumps({
            p: {
                "scalepsi_med_iqr_s": f"{stats_out['scalepsi'][p]['median']/1000:.2f} (IQR {stats_out['scalepsi'][p]['iqr']/1000:.2f})",
                "mcpsi_med_iqr_s":    f"{stats_out['mcpsi'][p]['median']/1000:.2f} (IQR {stats_out['mcpsi'][p]['iqr']/1000:.2f})",
                "speedup":            round(stats_out['mcpsi'][p]['median'] / stats_out['scalepsi'][p]['median'], 3)
            } for p in ["LAN", "WAN_100M", "WAN_50M"]
        }, indent=2), flush=True)

        # =====================================================================
        # 2. McPSI Peak RSS Scaling across n in {1024, 4096, 16384} (--CR 1 --cache 1)
        # =====================================================================
        set_net_profile("LAN")
        rss_out = []
        for n in [1024, 4096, 16384]:
            r = run_mcpsi_with_rss(ip_a, ip_b, n=n, cr=1, cache=1, threads=8, timeout=600)
            assert not r["failed"], f"McPSI RSS failed at n={n}: {r}"
            rec = {
                "n": n,
                "p0_peak_rss_mb": r["p0"]["peak_rss_mb"],
                "p1_peak_rss_mb": r["p1"]["peak_rss_mb"],
                "total_both_parties_rss_mb": round(r["p0"]["peak_rss_mb"] + r["p1"]["peak_rss_mb"], 2),
                "setup_ms": max(r["p0"]["setup"]["ms"], r["p1"]["setup"]["ms"]),
                "offline_ms": max(r["p0"]["offline"]["ms"], r["p1"]["offline"]["ms"]),
                "online_ms": max(r["p0"]["online"]["ms"], r["p1"]["online"]["ms"]),
            }
            rss_out.append(rec)
            print(f"[McPSI-RSS] n={n}: P0={rec['p0_peak_rss_mb']:.1f}MB P1={rec['p1_peak_rss_mb']:.1f}MB (sum={rec['total_both_parties_rss_mb']:.1f}MB)", flush=True)
        (RESULTS / "exp9_mcpsi_rss.json").write_text(json.dumps(rss_out, indent=2))

        # =====================================================================
        # 3. Unified Full 8-Stage Zero-Dealer Exp1A at n=65536 (LAN)
        # =====================================================================
        print("[Exp1A-Unified] Running complete 8-stage zero-dealer ScalePSI at n=65536 (LAN)...", flush=True)
        t0 = time.time()
        r_full = run_scalepsi(ip_a, n=65536, mode="full", sched="parallel", downstream="threshold", threshold=100, threads=8, timeout=900)
        dt = time.time() - t0
        print(f"[Exp1A-Unified] DONE in {dt:.1f}s: off={max(r_full['alice']['offline_ms'],r_full['bob']['offline_ms'])/1000:.2f}s on={max(r_full['alice']['online_ms'],r_full['bob']['online_ms'])/1000:.2f}s ds={r_full['alice']['downstream']['ms']:.1f}ms RSS_A={r_full['alice']['peak_rss_mb']:.1f}MB RSS_B={r_full['bob']['peak_rss_mb']:.1f}MB", flush=True)
        (RESULTS / "exp1a_full_e2e_65536.json").write_text(json.dumps(r_full, indent=2))

    finally:
        teardown_containers()

if __name__ == "__main__":
    main()
