#!/usr/bin/env python3
"""
Reproducible Two-Container Docker Benchmark Suite for ScalePSI.
Deploys Alice and Bob in two isolated Linux containers connected over a Docker
bridge network (`scalepsi-bench-net`), shaping eth0 with `tc netem` for LAN/WAN.
"""
import json, math, os, subprocess, sys, time
from pathlib import Path
from statistics import median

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
    # Get Alice IP on bridge network
    ip = sh(["docker", "inspect", "-f", f'{{{{(index .NetworkSettings.Networks "{NET}").IPAddress}}}}', "scalepsi-alice"]).stdout.strip()
    print(f"[Docker] Containers started. scalepsi-alice IP = {ip}", flush=True)
    return ip

def teardown_containers():
    for name in ["scalepsi-alice", "scalepsi-bob"]:
        sh(["docker", "rm", "-f", name], check=False)

def set_net_profile(profile_name):
    p = NET_PROFILES[profile_name]
    cmd = f"tc qdisc replace dev eth0 root netem delay {p['delay']} rate {p['rate']} limit 50000"
    for name in ["scalepsi-alice", "scalepsi-bob"]:
        sh(["docker", "exec", name, "bash", "-c", cmd])
    print(f"[Netem] Applied {profile_name}: {p['desc']}", flush=True)

_port_ctr = 20000
def run_pair(alice_ip, n=65536, K=0, D=0, overlap=128, mode="online-only",
             sched="parallel", downstream="none", threshold=100, threads=8,
             timeout=600):
    global _port_ctr
    _port_ctr += 1
    port = _port_ctr
    common = ["--n", str(n), "--overlap", str(overlap), "--mode", mode,
              "--schedule", sched, "--downstream", downstream,
              "--threshold", str(threshold), "--threads", str(threads)]
    if K > 0: common += ["--K", str(K)]
    if D > 0: common += ["--D", str(D)]

    cmd_a = ["docker", "exec", "scalepsi-alice", "/work/impl/build/scalepsi",
             "--role", "alice", "--port", str(port)] + common
    cmd_b = ["docker", "exec", "scalepsi-bob", "/work/impl/build/scalepsi",
             "--role", "bob", "--host", alice_ip, "--port", str(port)] + common

    pa = subprocess.Popen(cmd_a, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    time.sleep(0.15)
    pb = subprocess.Popen(cmd_b, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

    out_b, err_b = pb.communicate(timeout=timeout)
    out_a, err_a = pa.communicate(timeout=timeout)
    if pa.returncode != 0 or pb.returncode != 0:
        raise RuntimeError(f"Pair failed (rcA={pa.returncode}, rcB={pb.returncode}):\nA:{out_a}\n{err_a}\nB:{out_b}\n{err_b}")
    ja = json.loads(out_a)
    jb = json.loads(out_b)
    assert ja["verified"] and jb["verified"] and not ja["aborted"] and not jb["aborted"]
    return {"alice": ja, "bob": jb}

def exact_bob_overflow_bits(n, K, D):
    # Compute -log2(K * Pr[Bin(n, 2/K) >= D+1]) accurately
    p = 2.0 / K
    q = 1.0 - p
    # log Pr[X = k] using lgamma
    log_p = math.log(p)
    log_q = math.log(q)
    lg_n1 = math.lgamma(n + 1)
    terms = []
    for k in range(D + 1, min(n + 1, D + 300)):
        lp = lg_n1 - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * log_p + (n - k) * log_q
        terms.append(lp)
    if not terms:
        return 128.0
    m = max(terms)
    s = sum(math.exp(t - m) for t in terms)
    log_tail = math.log(K) + m + math.log(s)
    # Two comparisons in Theorem 1 => 2 * delta_load
    log2_total = (log_tail + math.log(2.0)) / math.log(2.0)
    return -log2_total

def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "fast"
    alice_ip = setup_containers()
    try:
        if which == "exp1b_refresh":
            # Re-run Exp1B (LAN/WAN_100M/WAN_50M parallel+serial) + Exp6 (threads) + Exp2 WAN_100M online
            exp1b = []
            for prof in ["LAN", "WAN_100M", "WAN_50M"]:
                set_net_profile(prof)
                scheds = ["parallel", "serial"] if prof in ("LAN", "WAN_50M") else ["parallel"]
                for sc in scheds:
                    trials = []
                    for t in range(3):
                        r = run_pair(alice_ip, n=65536, overlap=128, mode="online-only", sched=sc, threads=8)
                        trials.append(r)
                        print(f"[Exp1B] {prof} {sc} trial {t+1}: A_on={r['alice']['online_ms']:.1f}ms B_on={r['bob']['online_ms']:.1f}ms lag_A={r['alice']['online_breakdown_ms']['lagrange']:.1f}ms rounds={r['alice']['online_rounds']} bytes={r['alice']['online_sent_bytes']+r['alice']['online_recv_bytes']}", flush=True)
                    med_on = median(max(x["alice"]["online_ms"], x["bob"]["online_ms"]) for x in trials)
                    exp1b.append({
                        "network": prof, "network_desc": NET_PROFILES[prof]["desc"],
                        "schedule": sc, "median_online_ms": med_on,
                        "online_bytes": trials[0]["alice"]["online_sent_bytes"] + trials[0]["alice"]["online_recv_bytes"],
                        "online_rounds": trials[0]["alice"]["online_rounds"],
                        "trials": trials
                    })
            (RESULTS / "exp1b_online_net_65536.json").write_text(json.dumps(exp1b, indent=2))

            # Update Exp2 WAN_100M entries while preserving full LAN entries
            exp2_old = json.loads((RESULTS / "exp2_scaling.json").read_text())
            exp2 = [x for x in exp2_old if x["mode"] == "full"]
            set_net_profile("WAN_100M")
            for n in [1024, 4096, 16384, 65536]:
                r_on = run_pair(alice_ip, n=n, overlap=min(128, n//4), mode="online-only", sched="parallel", threads=8)
                print(f"[Exp2-ON-WAN100M] n={n}: on={max(r_on['alice']['online_ms'], r_on['bob']['online_ms']):.1f}ms bytes={r_on['alice']['online_sent_bytes']+r_on['alice']['online_recv_bytes']}", flush=True)
                exp2.append({"n": n, "network": "WAN_100M", "mode": "online-only", "result": r_on})
            (RESULTS / "exp2_scaling.json").write_text(json.dumps(exp2, indent=2))

            # Re-run Exp6 (Thread scaling 1,2,4,8 at n=65536 LAN)
            exp6 = []
            set_net_profile("LAN")
            for th in [1, 2, 4, 8]:
                r = run_pair(alice_ip, n=65536, overlap=128, mode="online-only", sched="parallel", threads=th)
                ms = max(r["alice"]["online_ms"], r["bob"]["online_ms"])
                print(f"[Exp6-Threads] threads={th}: on={ms:.1f}ms breakdown_A={r['alice']['online_breakdown_ms']}", flush=True)
                exp6.append({"threads": th, "online_ms": ms, "result": r})
            (RESULTS / "exp6_threads.json").write_text(json.dumps(exp6, indent=2))

        if which == "exp4_exp5_refresh":
            # Refresh Exp4 & Exp5 with optimized SubproductTree so all tables & figures are 100% consistent
            exp4 = {"cardinality_invariance": [], "downstream_apps": []}
            set_net_profile("LAN")
            for ov in [0, 1, 99, 100, 1024, 32768, 65536]:
                r = run_pair(alice_ip, n=65536, overlap=ov, mode="online-only", sched="parallel", threads=8)
                tot_b = r["alice"]["online_sent_bytes"] + r["alice"]["online_recv_bytes"]
                ms = max(r["alice"]["online_ms"], r["bob"]["online_ms"])
                print(f"[Exp4-Card] overlap={ov}: on={ms:.1f}ms bytes={tot_b} rounds={r['alice']['online_rounds']}", flush=True)
                exp4["cardinality_invariance"].append({"overlap": ov, "online_ms": ms, "online_bytes": tot_b, "rounds": r["alice"]["online_rounds"], "result": r})

            for prof in ["LAN", "WAN_100M"]:
                set_net_profile(prof)
                for app, ov in [("threshold", 99), ("threshold", 100), ("weighted", 128)]:
                    r = run_pair(alice_ip, n=65536, overlap=ov, mode="online-only", sched="parallel",
                                 downstream=app, threshold=100, threads=8)
                    ds = r["alice"]["downstream"]
                    print(f"[Exp4-App] {prof} {app} ov={ov}: join_on={max(r['alice']['online_ms'],r['bob']['online_ms']):.1f}ms ds={ds['ms']:.1f}ms ds_bytes={ds['bytes']} bit={ds['threshold_bit']} wsum={ds['weighted_sum']}", flush=True)
                    exp4["downstream_apps"].append({"network": prof, "app": app, "overlap": ov, "result": r})
            (RESULTS / "exp4_cardinality_downstream.json").write_text(json.dumps(exp4, indent=2))

            exp5 = []
            configs = [
                (1024, 229, "40-bit (Canonical)"),
                (1024, 248, "50-bit"),
                (1024, 266, "60-bit"),
                (1024, 273, "64-bit"),
                (512,  399, "K=512 (40-bit)"),
                (2048, 138, "K=2048 (40-bit)"),
            ]
            for prof in ["LAN", "WAN_100M"]:
                set_net_profile(prof)
                for K, D, label in configs:
                    sec_bits = exact_bob_overflow_bits(65536, K, D)
                    r = run_pair(alice_ip, n=65536, K=K, D=D, overlap=128, mode="online-only", sched="parallel", threads=8)
                    ms = max(r["alice"]["online_ms"], r["bob"]["online_ms"])
                    ob = r["alice"]["online_sent_bytes"] + r["alice"]["online_recv_bytes"]
                    print(f"[Exp5-Sens] {prof} {label} (K={K}, D={D}, stat={sec_bits:.1f}b): on={ms:.1f}ms bytes={ob/1e6:.2f}MB RSS_A={r['alice']['peak_rss_mb']:.0f}MB", flush=True)
                    exp5.append({"network": prof, "label": label, "K": K, "D": D, "stat_bits": round(sec_bits, 2),
                                 "online_ms": ms, "online_bytes": ob, "result": r})
            (RESULTS / "exp5_sensitivity.json").write_text(json.dumps(exp5, indent=2))

        if which in ("fast", "all"):
            # --- EXP 1B: Canonical n=65536 Online across LAN, WAN_100M, WAN_50M + Parallel vs Serial ---
            exp1b = []
            for prof in ["LAN", "WAN_100M", "WAN_50M"]:
                set_net_profile(prof)
                scheds = ["parallel", "serial"] if prof in ("LAN", "WAN_50M") else ["parallel"]
                for sc in scheds:
                    trials = []
                    for t in range(3):
                        r = run_pair(alice_ip, n=65536, overlap=128, mode="online-only", sched=sc, threads=8)
                        trials.append(r)
                        print(f"[Exp1B] {prof} {sc} trial {t+1}: A_on={r['alice']['online_ms']:.1f}ms B_on={r['bob']['online_ms']:.1f}ms rounds={r['alice']['online_rounds']} bytes={r['alice']['online_sent_bytes']+r['alice']['online_recv_bytes']}", flush=True)
                    med_on = median(max(x["alice"]["online_ms"], x["bob"]["online_ms"]) for x in trials)
                    exp1b.append({
                        "network": prof, "network_desc": NET_PROFILES[prof]["desc"],
                        "schedule": sc, "median_online_ms": med_on,
                        "online_bytes": trials[0]["alice"]["online_sent_bytes"] + trials[0]["alice"]["online_recv_bytes"],
                        "online_rounds": trials[0]["alice"]["online_rounds"],
                        "trials": trials
                    })
            (RESULTS / "exp1b_online_net_65536.json").write_text(json.dumps(exp1b, indent=2))

            # --- EXP 2: Scaling n in {1024, 4096, 16384, 65536} ---
            exp2 = []
            set_net_profile("LAN")
            for n in [1024, 4096, 16384]:
                r_full = run_pair(alice_ip, n=n, overlap=min(128, n//4), mode="full", sched="parallel", threads=8)
                print(f"[Exp2-FULL-LAN] n={n}: off={r_full['alice']['offline_ms']:.1f}ms on={r_full['alice']['online_ms']:.1f}ms RSS_A={r_full['alice']['peak_rss_mb']:.1f}MB RSS_B={r_full['bob']['peak_rss_mb']:.1f}MB", flush=True)
                exp2.append({"n": n, "network": "LAN", "mode": "full", "result": r_full})
            set_net_profile("WAN_100M")
            for n in [1024, 4096, 16384, 65536]:
                r_on = run_pair(alice_ip, n=n, overlap=min(128, n//4), mode="online-only", sched="parallel", threads=8)
                print(f"[Exp2-ON-WAN100M] n={n}: on={max(r_on['alice']['online_ms'], r_on['bob']['online_ms']):.1f}ms bytes={r_on['alice']['online_sent_bytes']+r_on['alice']['online_recv_bytes']}", flush=True)
                exp2.append({"n": n, "network": "WAN_100M", "mode": "online-only", "result": r_on})
            (RESULTS / "exp2_scaling.json").write_text(json.dumps(exp2, indent=2))

            # --- EXP 4: Cardinality-Invariance + Downstream Certified Apps (n=65536) ---
            exp4 = {"cardinality_invariance": [], "downstream_apps": []}
            set_net_profile("LAN")
            for ov in [0, 1, 99, 100, 1024, 32768, 65536]:
                r = run_pair(alice_ip, n=65536, overlap=ov, mode="online-only", sched="parallel", threads=8)
                tot_b = r["alice"]["online_sent_bytes"] + r["alice"]["online_recv_bytes"]
                ms = max(r["alice"]["online_ms"], r["bob"]["online_ms"])
                print(f"[Exp4-Card] overlap={ov}: on={ms:.1f}ms bytes={tot_b} rounds={r['alice']['online_rounds']}", flush=True)
                exp4["cardinality_invariance"].append({"overlap": ov, "online_ms": ms, "online_bytes": tot_b, "rounds": r["alice"]["online_rounds"], "result": r})

            for prof in ["LAN", "WAN_100M"]:
                set_net_profile(prof)
                for app, ov in [("threshold", 99), ("threshold", 100), ("weighted", 128)]:
                    r = run_pair(alice_ip, n=65536, overlap=ov, mode="online-only", sched="parallel",
                                 downstream=app, threshold=100, threads=8)
                    ds = r["alice"]["downstream"]
                    print(f"[Exp4-App] {prof} {app} ov={ov}: join_on={max(r['alice']['online_ms'],r['bob']['online_ms']):.1f}ms ds={ds['ms']:.1f}ms ds_bytes={ds['bytes']} bit={ds['threshold_bit']} wsum={ds['weighted_sum']}", flush=True)
                    exp4["downstream_apps"].append({"network": prof, "app": app, "overlap": ov, "result": r})
            (RESULTS / "exp4_cardinality_downstream.json").write_text(json.dumps(exp4, indent=2))

            # --- EXP 5: Security Parameter Sensitivity (D & K at n=65536) ---
            exp5 = []
            configs = [
                (1024, 229, "40-bit (Canonical)"),
                (1024, 248, "50-bit"),
                (1024, 266, "60-bit"),
                (1024, 273, "64-bit"),
                (512,  399, "K=512 (40-bit)"),
                (2048, 138, "K=2048 (40-bit)"),
            ]
            for prof in ["LAN", "WAN_100M"]:
                set_net_profile(prof)
                for K, D, label in configs:
                    sec_bits = exact_bob_overflow_bits(65536, K, D)
                    r = run_pair(alice_ip, n=65536, K=K, D=D, overlap=128, mode="online-only", sched="parallel", threads=8)
                    ms = max(r["alice"]["online_ms"], r["bob"]["online_ms"])
                    ob = r["alice"]["online_sent_bytes"] + r["alice"]["online_recv_bytes"]
                    print(f"[Exp5-Sens] {prof} {label} (K={K}, D={D}, stat={sec_bits:.1f}b): on={ms:.1f}ms bytes={ob/1e6:.2f}MB RSS_A={r['alice']['peak_rss_mb']:.0f}MB", flush=True)
                    exp5.append({"network": prof, "label": label, "K": K, "D": D, "stat_bits": round(sec_bits, 2),
                                 "online_ms": ms, "online_bytes": ob, "result": r})
            (RESULTS / "exp5_sensitivity.json").write_text(json.dumps(exp5, indent=2))

            # --- EXP 6: Thread Scaling Ablation (1, 2, 4, 8 threads at n=65536 LAN) ---
            exp6 = []
            set_net_profile("LAN")
            for th in [1, 2, 4, 8]:
                r = run_pair(alice_ip, n=65536, overlap=128, mode="online-only", sched="parallel", threads=th)
                ms = max(r["alice"]["online_ms"], r["bob"]["online_ms"])
                print(f"[Exp6-Threads] threads={th}: on={ms:.1f}ms breakdown_A={r['alice']['online_breakdown_ms']}", flush=True)
                exp6.append({"threads": th, "online_ms": ms, "result": r})
            (RESULTS / "exp6_threads.json").write_text(json.dumps(exp6, indent=2))

        if which in ("full65536", "all"):
            # --- EXP 1A: Full 8-Stage Zero-Dealer End-to-End at n=65536 (LAN) ---
            set_net_profile("LAN")
            print("[Exp1A] Starting FULL 8-stage zero-dealer end-to-end run at n=65536 (LAN)...", flush=True)
            t0 = time.time()
            r = run_pair(alice_ip, n=65536, overlap=128, mode="full", sched="parallel",
                         downstream="threshold", threshold=100, threads=8, timeout=900)
            dt = time.time() - t0
            print(f"[Exp1A] COMPLETED in {dt:.1f}s! A_off={r['alice']['offline_ms']/1000:.2f}s A_on={r['alice']['online_ms']:.1f}ms RSS_A={r['alice']['peak_rss_mb']:.1f}MB RSS_B={r['bob']['peak_rss_mb']:.1f}MB", flush=True)
            (RESULTS / "exp1a_full_e2e_65536.json").write_text(json.dumps(r, indent=2))

    finally:
        teardown_containers()

if __name__ == "__main__":
    main()
