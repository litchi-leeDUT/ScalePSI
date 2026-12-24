#!/usr/bin/env python3
"""
Publication-grade ACM CCS Vector Figure Generator for ScalePSI.
Reads all raw JSON experimental logs under impl/results/ and outputs
4 publication-ready vector PDF figures (plus 300-DPI PNG previews for visual QA)
into impl/results/figures/:
  1. fig1_sota_comparison.pdf    -- Head-to-head SOTA online comm & LAN/WAN latency (n=2^16)
  2. fig2_scaling.pdf            -- Multi-scale scaling n in {2^10..2^16}: Online MB, WAN-100M, Offline
  3. fig3_ablations.pdf          -- Comprehensive 4-panel ablation study (Abl-1 through Abl-6)
  4. fig4_invariance_threads.pdf -- Cardinality-invariance & multi-thread stage breakdown (n=2^16)

All figures embed TrueType (Type 42) fonts for ACM PDF eXpress compliance and use
a colorblind-safe Okabe-Ito-inspired academic palette sized for acmart sigconf (7.0 in width).
"""
import json
from pathlib import Path
import numpy as np
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter, LogLocator, NullFormatter

# ----------------------------------------------------------------------------
# Global ACM CCS Publication Typography & Style
# ----------------------------------------------------------------------------
mpl.rcParams.update({
    "pdf.fonttype": 42,          # Embed TrueType (never Type 3) for ACM eXpress
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.serif": ["Times New Roman", "DejaVu Serif", "Liberation Serif"],
    "mathtext.fontset": "stix",
    "font.size": 8.5,
    "axes.titlesize": 9.0,
    "axes.titleweight": "bold",
    "axes.labelsize": 8.5,
    "xtick.labelsize": 7.8,
    "ytick.labelsize": 7.8,
    "legend.fontsize": 7.4,
    "axes.linewidth": 0.75,
    "grid.linewidth": 0.45,
    "grid.alpha": 0.35,
    "lines.linewidth": 1.6,
    "lines.markersize": 5.2,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.04,
})

# Colorblind-safe academic palette (Okabe-Ito refined)
C_OURS   = "#005AB5"   # Deep Royal Blue (ScalePSI - primary highlight)
C_MCPSI  = "#D55E00"   # Vermilion Orange (McPSI PETS'25)
C_SH     = "#882255"   # Burgundy Wine (SH-DOPRF CCS'26)
C_VOLE   = "#6C757D"   # Slate Gray (VOLE-PSI Semi-Honest)
C_MASCOT = "#117733"   # Forest Green (MP-SPDZ MASCOT)
C_BASE   = "#B0B8C1"   # Muted Cool Gray (Ablation baseline)
C_MID    = "#56B4E9"   # Sky Blue (Intermediate variant)
C_ACCENT = "#CC79A7"   # Soft Magenta (Secondary accent)
C_GOLD   = "#E69F00"   # Amber Gold (Tertiary highlight)

RES = Path(__file__).resolve().parent.parent / "results"
FIG = RES / "figures"
FIG.mkdir(parents=True, exist_ok=True)


def load_all():
    return {
        "e1a":  json.loads((RES / "exp1a_full_e2e_65536.json").read_text()),
        "e1b":  json.loads((RES / "exp1b_online_net_65536.json").read_text()),
        "e2":   json.loads((RES / "exp2_scaling.json").read_text()),
        "e3mp": json.loads((RES / "exp3_mpspdz.json").read_text()),
        "e3s":  json.loads((RES / "exp3_sota_baselines.json").read_text()),
        "e4":   json.loads((RES / "exp4_cardinality_downstream.json").read_text()),
        "e5":   json.loads((RES / "exp5_sensitivity.json").read_text()),
        "e6":   json.loads((RES / "exp6_threads.json").read_text()),
        "e8":   json.loads((RES / "exp8_stats_10trials.json").read_text()),
        "e9":   json.loads((RES / "exp9_mcpsi_rss.json").read_text()),
        "e10":  json.loads((RES / "exp10_volepsi_tcp.json").read_text()),
        "abl":  json.loads((RES / "ablation_suite.json").read_text()),
    }


def style_axes(ax, ygrid=True, xgrid=False):
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.tick_params(direction="out", length=3, width=0.7)
    if ygrid:
        ax.yaxis.grid(True, linestyle="--", zorder=0)
    if xgrid:
        ax.xaxis.grid(True, linestyle="--", zorder=0)
    ax.set_axisbelow(True)


def save_fig(fig, stem):
    pdf_path = FIG / f"{stem}.pdf"
    png_path = FIG / f"{stem}.png"
    fig.savefig(pdf_path, format="pdf")
    fig.savefig(png_path, format="png", dpi=300)
    plt.close(fig)
    print(f"[Saved] {pdf_path.name} & {png_path.name}")


# ============================================================================
# FIGURE 1: Head-to-Head SOTA Comparison at n = 2^16 (2 panels, 7.0 x 2.55 in)
# ============================================================================
def plot_fig1(D):
    e8  = D["e8"]
    e10 = D["e10"]

    ours_lan  = e8["scalepsi"]["LAN"]["median"] / 1000.0
    ours_w100 = e8["scalepsi"]["WAN_100M"]["median"] / 1000.0
    ours_w50  = e8["scalepsi"]["WAN_50M"]["median"] / 1000.0
    ours_mb   = e8["scalepsi"]["LAN"]["online_bytes"] / 1e6
    ours_err  = [
        [(e8["scalepsi"][p]["median"] - e8["scalepsi"][p]["q25"])/1000.0 for p in ["LAN", "WAN_100M", "WAN_50M"]],
        [(e8["scalepsi"][p]["q75"] - e8["scalepsi"][p]["median"])/1000.0 for p in ["LAN", "WAN_100M", "WAN_50M"]],
    ]

    mc_lan  = e8["mcpsi"]["LAN"]["median"] / 1000.0
    mc_w100 = e8["mcpsi"]["WAN_100M"]["median"] / 1000.0
    mc_w50  = e8["mcpsi"]["WAN_50M"]["median"] / 1000.0
    mc_mb   = e8["mcpsi"]["LAN"]["online_bytes"] / 1e6
    mc_err  = [
        [(e8["mcpsi"][p]["median"] - e8["mcpsi"][p]["q25"])/1000.0 for p in ["LAN", "WAN_100M", "WAN_50M"]],
        [(e8["mcpsi"][p]["q75"] - e8["mcpsi"][p]["median"])/1000.0 for p in ["LAN", "WAN_100M", "WAN_50M"]],
    ]
    vp_lan  = e10["networks"]["LAN"]["median"]
    vp_w100 = e10["networks"]["WAN_100M"]["median"]
    vp_w50  = e10["networks"]["WAN_50M"]["median"]
    vp_mb   = e10["networks"]["LAN"]["total_bytes"] / 1e6
    vp_err  = [
        [e10["networks"][p]["median"] - e10["networks"][p]["q25"] for p in ["LAN", "WAN_100M", "WAN_50M"]],
        [e10["networks"][p]["q75"] - e10["networks"][p]["median"] for p in ["LAN", "WAN_100M", "WAN_50M"]],
    ]
    sh_mb   = 129.0

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.55), gridspec_kw={"width_ratios": [1.05, 1.15]})

    # --- Panel (a): Online Communication at n=2^16 ---
    labels = ["VOLE-PSI\n(Semi-Honest)", "ScalePSI\n(Ours, Hides Card.)", "McPSI\n(PETS'25)", "SH-DOPRF\n(CCS'26)"]
    vals   = [vp_mb, ours_mb, mc_mb, sh_mb]
    colors = [C_VOLE, C_OURS, C_MCPSI, C_SH]
    hatches = ["///", "", "", ""]
    x = np.arange(len(labels))
    bars = ax1.bar(x, vals, width=0.56, color=colors, edgecolor="#222222", linewidth=0.7, zorder=3)
    for b, h in zip(bars, hatches):
        if h:
            b.set_hatch(h)
            b.set_facecolor("#CFD4DA")
    ax1.set_yscale("log")
    ax1.set_ylim(3, 380)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=7.2)
    ax1.set_ylabel("Online Communication (MB)")
    ax1.set_title("(a) Online Communication ($n = 2^{16}$)")
    style_axes(ax1, ygrid=True)

    # Value & ratio labels
    annots = [
        f"{vp_mb:.2f} MB\n(0.58×)",
        f"{ours_mb:.2f} MB\n(1.00×)",
        f"{mc_mb:.2f} MB\n({mc_mb/ours_mb:.2f}×)",
        f"{sh_mb:.1f} MB\n({sh_mb/ours_mb:.2f}×)",
    ]
    for i, (b, txt) in enumerate(zip(bars, annots)):
        fw = "bold" if i == 1 else "normal"
        col = C_OURS if i == 1 else "#222222"
        ax1.text(b.get_x() + b.get_width()/2, vals[i] * 1.13, txt,
                 ha="center", va="bottom", fontsize=7.0, fontweight=fw, color=col)

    # --- Panel (b): Online Latency across LAN / WAN-100M / WAN-50M ---
    nets = ["LAN\n(10G, 0.2ms)", "WAN-100M\n(100M, 40ms)", "WAN-50M\n(50M, 80ms)"]
    vp_t   = [vp_lan, vp_w100, vp_w50]
    ours_t = [ours_lan, ours_w100, ours_w50]
    mc_t   = [mc_lan, mc_w100, mc_w50]
    nx = np.arange(len(nets))
    w = 0.26
    b0 = ax2.bar(nx - w, vp_t, yerr=vp_err, capsize=2.0, error_kw=dict(lw=0.8, ecolor="#222222"),
                 width=w, color="#CFD4DA", edgecolor="#222222", linewidth=0.7, hatch="///",
                 label="VOLE-PSI (Semi-Honest)", zorder=3)
    b1 = ax2.bar(nx, ours_t, yerr=ours_err, capsize=2.0, error_kw=dict(lw=0.8, ecolor="#111111"),
                 width=w, color=C_OURS, edgecolor="#222222", linewidth=0.7,
                 label="ScalePSI (Ours, Hides $|X\\cap Y|$)", zorder=3)
    b2 = ax2.bar(nx + w, mc_t, yerr=mc_err, capsize=2.0, error_kw=dict(lw=0.8, ecolor="#111111"),
                 width=w, color=C_MCPSI, edgecolor="#222222", linewidth=0.7,
                 label="McPSI (PETS'25, Leaks $|X\\cap Y|$)", zorder=3)

    ax2.set_ylim(0, 14.8)
    ax2.set_xticks(nx)
    ax2.set_xticklabels(nets, fontsize=7.4)
    ax2.set_ylabel("Online Wall-Clock Time (s)")
    ax2.set_title("(b) Online Latency Across Networks ($n = 2^{16}$, 8 Threads)")
    style_axes(ax2, ygrid=True)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#CCCCCC", fontsize=6.8)

    for i in range(len(nets)):
        ax2.text(nx[i] - w, vp_t[i] + vp_err[1][i] + 0.18, f"{vp_t[i]:.2f}s", ha="center", va="bottom",
                 fontsize=6.3, color="#444444")
        ax2.text(nx[i], ours_t[i] + ours_err[1][i] + 0.18, f"{ours_t[i]:.2f}s", ha="center", va="bottom",
                 fontsize=6.5, fontweight="bold", color=C_OURS)
        ax2.text(nx[i] + w, mc_t[i] + mc_err[1][i] + 0.18, f"{mc_t[i]:.2f}s", ha="center", va="bottom",
                 fontsize=6.3, color="#333333")
        sp = mc_t[i] / ours_t[i]
        top_y = max(ours_t[i] + ours_err[1][i], mc_t[i] + mc_err[1][i]) + 1.25
        ax2.annotate(f"{sp:.2f}× vs. McPSI", xy=(nx[i] + w*0.45, top_y), ha="center", va="bottom",
                     fontsize=6.5, fontweight="bold", color=C_OURS,
                     bbox=dict(boxstyle="round,pad=0.16", fc="#EBF3FC", ec=C_OURS, lw=0.55))

    fig.tight_layout(w_pad=1.6)
    save_fig(fig, "fig1_sota_comparison")


# ============================================================================
# FIGURE 2: Multi-Scale Scaling n in {2^10..2^16} (3 panels, 7.0 x 2.45 in)
# ============================================================================
def plot_fig2(D):
    e1a, e1b, e2, e3mp, e3s = D["e1a"], D["e1b"], D["e2"], D["e3mp"], D["e3s"]
    full_map = {x["n"]: x["result"] for x in e2 if x["mode"] == "full"}
    full_map[65536] = e1a
    wan_med  = {x["n"]: x.get("median_online_ms", max(x["result"]["alice"]["online_ms"], x["result"]["bob"]["online_ms"]))/1000.0 for x in e2 if x["network"] == "WAN_100M"}
    mc_full  = {x["n"]: x for x in e3s["mcpsi_full_lan"]}
    mc_on    = {(x["network"], x["n"]): x for x in e3s["mcpsi_online_net"]}
    vp_map   = {x["n"]: x for x in e3s["volepsi_cpsi"]}
    ours_w100_65 = D["e8"]["scalepsi"]["WAN_100M"]["median"] / 1000.0
    mc_w100_65   = D["e8"]["mcpsi"]["WAN_100M"]["median"] / 1000.0

    ns = [1024, 4096, 16384, 65536]
    xs = [10, 12, 14, 16]

    ours_on_mb = [(full_map[n]["alice"]["online_sent_bytes"] + full_map[n]["alice"]["online_recv_bytes"])/1e6 for n in ns]
    mc_on_mb   = [mc_on[("LAN", n)]["online_bytes"]/1e6 for n in ns]
    vp_on_mb   = [vp_map[n]["total_bytes"]/1e6 for n in ns]

    ours_wan_s = [ours_w100_65 if n == 65536 else wan_med[n] for n in ns]
    mc_wan_s   = [mc_w100_65 if n == 65536 else mc_on[("WAN_100M", n)]["median_online_ms"]/1000.0 for n in ns]

    ours_off_s = [max(full_map[n]["alice"]["offline_ms"], full_map[n]["bob"]["offline_ms"])/1000.0 for n in ns]
    mc_off_ns  = [1024, 4096, 16384]
    mc_off_xs  = [10, 12, 14]
    mc_off_s   = [(mc_full[n]["setup_ms"] + mc_full[n]["offline_ms"])/1000.0 for n in mc_off_ns]

    # MP-SPDZ MASCOT points
    mp_on_xs = [6, 7]  # n=64, 128
    mp_on_mb = [x["online_mb_total"] for x in e3mp if "online_mb_total" in x]
    mp_off_xs = [6, 7, 10]
    mp_off_s  = [x.get("offline_s", x.get("time_s")) for x in e3mp]

    fig, (ax1, ax2, ax3) = plt.subplots(1, 3, figsize=(7.0, 2.48))

    # --- Panel (a): Online Communication (log y) ---
    ax1.plot(xs, ours_on_mb, "-o", color=C_OURS,   label="ScalePSI (Ours)", zorder=4)
    ax1.plot(xs, mc_on_mb,   "-s", color=C_MCPSI,  label="McPSI (PETS'25)", zorder=3)
    ax1.plot(xs, vp_on_mb,   ":^", color=C_VOLE,   label="VOLE-PSI (Semi-Hon.)", zorder=2)
    ax1.plot(mp_on_xs, mp_on_mb, "--D", color=C_MASCOT, label="MASCOT (32b)", zorder=3)
    ax1.set_yscale("log")
    ax1.set_xticks([6, 10, 12, 14, 16])
    ax1.set_xticklabels(["$2^6$", "$2^{10}$", "$2^{12}$", "$2^{14}$", "$2^{16}$"])
    ax1.set_ylim(0.15, 75)
    ax1.set_xlabel("Input Set Size $n$")
    ax1.set_ylabel("Online Communication (MB)")
    ax1.set_title("(a) Online Comm. Scaling")
    style_axes(ax1, ygrid=True)
    ax1.annotate("2.40× less", xy=(16, ours_on_mb[-1]), xytext=(11.2, 0.30),
                 fontsize=7.0, fontweight="bold", color=C_OURS,
                 bbox=dict(boxstyle="round,pad=0.16", fc="#EBF3FC", ec=C_OURS, lw=0.5),
                 arrowprops=dict(arrowstyle="->", color=C_OURS, lw=0.8))

    # --- Panel (b): Online WAN-100M Latency ---
    ax2.plot(xs, ours_wan_s, "-o", color=C_OURS,  label="ScalePSI (Ours)", zorder=4)
    ax2.plot(xs, mc_wan_s,   "-s", color=C_MCPSI, label="McPSI (PETS'25)", zorder=3)
    ax2.set_xticks(xs)
    ax2.set_xticklabels(["$2^{10}$", "$2^{12}$", "$2^{14}$", "$2^{16}$"])
    ax2.set_ylim(0, 8.6)
    ax2.set_xlabel("Input Set Size $n$")
    ax2.set_ylabel("Online WAN-100M Time (s)")
    ax2.set_title("(b) Online WAN-100M Scaling")
    style_axes(ax2, ygrid=True)
    for xi, yo, ym in zip(xs, ours_wan_s, mc_wan_s):
        y_off = 0.28 if xi <= 12 else (0.45 if xi == 14 else 0.58)
        ax2.text(xi, yo - y_off, f"{yo:.2f}s", ha="center", va="top",
                 fontsize=6.7, fontweight="bold", color=C_OURS)
        ax2.text(xi, ym + 0.26, f"{ym:.2f}s", ha="center", va="bottom",
                 fontsize=6.7, color=C_MCPSI)
    ax2.annotate(f"{mc_w100_65/ours_w100_65:.2f}× faster", xy=(16, ours_wan_s[-1]), xytext=(10.5, 6.2),
                 fontsize=7.0, fontweight="bold", color=C_OURS,
                 bbox=dict(boxstyle="round,pad=0.16", fc="#EBF3FC", ec=C_OURS, lw=0.5),
                 arrowprops=dict(arrowstyle="->", color=C_OURS, lw=0.8))

    # --- Panel (c): Full Zero-Dealer Offline Time (log y) ---
    ax3.plot(xs, ours_off_s, "-o", color=C_OURS, label="ScalePSI (Ours)", zorder=4)
    ax3.plot(mc_off_xs, mc_off_s, "-s", color=C_MCPSI, label="McPSI (PETS'25)", zorder=3)
    # Dashed projection to OOM X marker at 2^16
    ax3.plot([14, 16], [mc_off_s[-1], 880], "--", color=C_MCPSI, linewidth=1.0, alpha=0.65, zorder=2)
    ax3.scatter([16], [880], marker="X", s=65, color="#B30000", zorder=5)
    ax3.text(15.5, 1180, "OOM\n(>9.7 GiB)", ha="center", va="bottom",
             fontsize=6.7, fontweight="bold", color="#B30000")
    ax3.plot(mp_off_xs, mp_off_s, "--D", color=C_MASCOT, label="MASCOT (32b)", zorder=3)
    ax3.set_yscale("log")
    ax3.set_xticks([6, 10, 12, 14, 16])
    ax3.set_xticklabels(["$2^6$", "$2^{10}$", "$2^{12}$", "$2^{14}$", "$2^{16}$"])
    ax3.set_ylim(1.0, 5800)
    ax3.set_xlabel("Input Set Size $n$")
    ax3.set_ylabel("Full Offline LAN Time (s)")
    ax3.set_title("(c) Zero-Dealer Offline Scaling")
    style_axes(ax3, ygrid=True)
    ax3.annotate("6.0–7.9× faster", xy=(14, ours_off_s[2]), xytext=(11.3, 2.2),
                 fontsize=6.8, fontweight="bold", color=C_OURS,
                 bbox=dict(boxstyle="round,pad=0.16", fc="#EBF3FC", ec=C_OURS, lw=0.5),
                 arrowprops=dict(arrowstyle="->", color=C_OURS, lw=0.8))

    # Unified top legend
    handles, labels = ax1.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", ncol=4, bbox_to_anchor=(0.5, 1.06),
               frameon=True, framealpha=0.95, edgecolor="#CCCCCC", columnspacing=1.3)
    fig.tight_layout(w_pad=1.2)
    save_fig(fig, "fig2_scaling")


# ============================================================================
# FIGURE 3: Comprehensive 6-Part Ablation Study (2x2 panels, 7.0 x 4.65 in)
# ============================================================================
def plot_fig3(D):
    abl = D["abl"]
    e1b = D["e1b"]
    e5  = D["e5"]

    fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(7.0, 4.65))

    # --- Panel (a): Bucket Mask & Proof Compression (log scale) ---
    a1 = abl["abl1_shared_coeffs"]
    a2 = abl["abl2_poly_checks_vs_full_trace"]
    cats = ["Bucket\nCoefficients", "Total Online\nTraffic", "Consistency\nProofs"]
    base_mb = [a1["unshared_ND_coeff_bytes"]/1e6, a1["unshared_total_online_bytes"]/1e6, a2["full_trace_qs_wire_bytes"]/1e6]
    ours_mb = [a1["shared_KD_coeff_bytes"]/1e6,   a1["shared_total_online_bytes"]/1e6,   a2["ours_proof_payload_bytes"]/1e6]
    ratios  = [a1["coeff_reduction_x"], a1["online_reduction_x"], a2["wire_reduction_x"]]
    x = np.arange(len(cats))
    w = 0.34
    ax1.bar(x - w/2, base_mb, width=w, color=C_BASE, edgecolor="#222222", linewidth=0.7,
            label="Per-Slot Masks / Full-Trace ZK", zorder=3)
    ax1.bar(x + w/2, ours_mb, width=w, color=C_OURS, edgecolor="#222222", linewidth=0.7,
            label="ScalePSI (Ours)", zorder=3)
    ax1.set_yscale("log")
    ax1.set_ylim(0.15, 3800)
    ax1.set_xticks(x)
    ax1.set_xticklabels(cats, fontsize=7.6)
    ax1.set_ylabel("Communication (MB, log scale)")
    ax1.set_title("(a) Shared Masks & Polynomial Checks")
    style_axes(ax1, ygrid=True)
    ax1.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, edgecolor="#CCCCCC",
               fontsize=6.7, columnspacing=0.9, handlelength=1.4)
    for i in range(len(cats)):
        ax1.text(x[i] - w/2, base_mb[i] * 1.15, f"{base_mb[i]:.0f} MB", ha="center", va="bottom", fontsize=6.8, color="#444444")
        ours_lbl = f"{ours_mb[i]:.2f} MB" if ours_mb[i] >= 1.0 else f"{ours_mb[i]*1000:.0f} KB"
        ax1.text(x[i] + w/2, ours_mb[i] * 1.18, f"{ours_lbl}\n({ratios[i]:.0f}×)" if ratios[i] >= 100 else f"{ours_lbl}\n({ratios[i]:.1f}×)",
                 ha="center", va="bottom", fontsize=6.8, fontweight="bold", color=C_OURS)

    # --- Panel (b): Subproduct Tree & WAN-50M Parallel Schedule ---
    a4 = abl["abl4_lagrange_progression_n65536"]
    w50_par = D["e8"]["scalepsi"]["WAN_50M"]["median"] / 1000.0
    w50_ser = [x for x in e1b if x["network"] == "WAN_50M" and x["schedule"] in ("serial", "serialized")][0]["median_online_ms"] / 1000.0

    b_labels = ["Naive\n$O(n^2)$", "Dual\nTree", "Single\nTree", "FFT+BLS\n(Ours)", "Serial\n(68 rds)", "Parallel\n(40 rds)"]
    b_vals   = [a4["naive_O_n2_ms"]/1000.0, a4["dual_tree_uncached_ms"]/1000.0,
                a4["single_tree_uncached_ms"]/1000.0, a4["ours_cached_inv_ms"]/1000.0,
                w50_ser, w50_par]
    b_cols   = [C_BASE, C_MID, "#2B8CBE", C_OURS, C_MCPSI, C_OURS]
    bx = np.array([0.0, 0.92, 1.84, 2.76, 4.15, 5.07])
    bars_b = ax2.bar(bx, b_vals, width=0.68, color=b_cols, edgecolor="#222222", linewidth=0.7, zorder=3)
    ax2.axvline(3.46, color="#888888", linestyle="--", linewidth=0.8)
    ax2.set_ylim(0, 11.4)
    ax2.set_xticks(bx)
    ax2.set_xticklabels(b_labels, fontsize=6.9)
    ax2.set_ylabel("Wall-Clock Time (s)")
    ax2.set_title("(b) Lagrange Evaluation & WAN-50M Schedule")
    style_axes(ax2, ygrid=True)
    for i, (xi, vi) in enumerate(zip(bx, b_vals)):
        fw = "bold" if i in (3, 5) else "normal"
        col = C_OURS if i in (3, 5) else "#333333"
        ax2.text(xi, vi + 0.18, f"{vi:.2f}s", ha="center", va="bottom", fontsize=6.8, fontweight=fw, color=col)
    ax2.text(1.38, 10.4, f"Lagrange: {a4['naive_O_n2_ms']/a4['ours_cached_inv_ms']:.1f}× speedup",
             ha="center", va="center", fontsize=7.0, fontweight="bold", color=C_OURS,
             bbox=dict(boxstyle="round,pad=0.2", fc="#EBF3FC", ec=C_OURS, lw=0.6))
    ax2.text(4.61, 10.4, f"Parallel: -{(1 - w50_par/w50_ser)*100:.1f}%",
             ha="center", va="center", fontsize=7.0, fontweight="bold", color=C_OURS,
             bbox=dict(boxstyle="round,pad=0.2", fc="#EBF3FC", ec=C_OURS, lw=0.6))

    # --- Panel (c): Bit-Tree Pareto Frontier (262,144 bit lines) ---
    t5a = abl["abl5a_bit_trees_262144"]
    wire_kb = [r["bytes"]/1e3 for r in t5a]
    comp_ms = [r["ms"] for r in t5a]
    # Sort by wire_kb for Pareto curve
    order = np.argsort(wire_kb)
    ax3.plot([wire_kb[i] for i in order], [comp_ms[i] for i in order], "--", color="#777777", linewidth=1.1, zorder=2)
    for i in range(len(t5a)):
        is_ours = (i == 2)
        ax3.scatter([wire_kb[i]], [comp_ms[i]],
                    s=85 if is_ours else 52,
                    marker="*" if is_ours else "o",
                    color=C_OURS if is_ours else (C_BASE if i == 0 else C_MCPSI),
                    edgecolors="#222222", linewidths=0.7, zorder=4)
    ax3.set_xscale("log")
    ax3.set_xlim(240, 6200)
    ax3.set_xticks([300, 500, 1000, 2000, 4000])
    ax3.set_xticklabels(["300", "500", "1,000", "2,000", "4,000"])
    ax3.xaxis.set_minor_formatter(NullFormatter())
    ax3.set_ylim(-3, 62)
    ax3.set_xlabel("Bit-Line Correlation Traffic (KB, log scale)")
    ax3.set_ylabel("GGM Tree Compute Time (ms)")
    ax3.set_title("(c) Bit-Line GGM Tree Tradeoff (262K Rows)")
    style_axes(ax3, ygrid=True, xgrid=True)

    # Carefully placed non-overlapping annotations
    ax3.annotate(f"10-tree\n({wire_kb[1]:.0f} KB, {comp_ms[1]:.1f} ms)",
                 xy=(wire_kb[1], comp_ms[1]), xytext=(520, 48),
                 fontsize=6.9, color="#333333",
                 arrowprops=dict(arrowstyle="->", color="#555555", lw=0.7))
    ax3.annotate(f"13-tree (Ours, -90.5%)\n({wire_kb[2]:.0f} KB, {comp_ms[2]:.1f} ms)",
                 xy=(wire_kb[2], comp_ms[2]), xytext=(650, 24),
                 fontsize=7.0, fontweight="bold", color=C_OURS,
                 bbox=dict(boxstyle="round,pad=0.2", fc="#EBF3FC", ec=C_OURS, lw=0.6),
                 arrowprops=dict(arrowstyle="->", color=C_OURS, lw=0.9))
    ax3.annotate(f"16-tree\n({wire_kb[3]:.0f} KB, {comp_ms[3]:.1f} ms)",
                 xy=(wire_kb[3], comp_ms[3]), xytext=(850, 5.5),
                 fontsize=6.9, color="#333333",
                 arrowprops=dict(arrowstyle="->", color="#555555", lw=0.7))
    ax3.annotate(f"Dense\n(4,194 KB, {comp_ms[0]:.1f} ms)",
                 xy=(wire_kb[0], comp_ms[0]), xytext=(2050, 14),
                 fontsize=6.9, color="#555555",
                 arrowprops=dict(arrowstyle="->", color="#777777", lw=0.7))

    # --- Panel (d): Statistical Security Parameter Sensitivity (K=1024) ---
    e5_lan = [x for x in e5 if x["network"] == "LAN" and x["K"] == 1024]
    e5_wan = [x for x in e5 if x["network"] == "WAN_100M" and x["K"] == 1024]
    Ds     = [x["D"] for x in e5_lan]
    sbits  = [x["stat_bits"] for x in e5_lan]
    on_mb  = [x["online_bytes"]/1e6 for x in e5_lan]
    wan_s  = [x["online_ms"]/1000.0 for x in e5_wan]

    dx = np.arange(len(Ds))
    b_sec = ax4.bar(dx - 0.18, sbits, width=0.36, color="#D6E6F4", edgecolor=C_OURS, linewidth=0.8,
                    label="Load-Failure Sec. (bits)", zorder=2)
    ax4.set_ylim(0, 132)
    ax4.set_yticks([0, 20, 40, 60, 80, 100])
    ax4.set_xticks(dx)
    ax4.set_xticklabels([f"$D={d}$" for d in Ds], fontsize=7.6)
    ax4.set_xlabel("Bucket Capacity $D$ ($K = 1024, n = 2^{16}$)")
    ax4.set_ylabel("Load-Failure Security (bits)", color=C_OURS)
    ax4.tick_params(axis="y", colors=C_OURS)
    ax4.set_title("(d) Load-Failure Margin vs. Online Cost")
    style_axes(ax4, ygrid=True)

    for xi, sb in zip(dx, sbits):
        ax4.text(xi - 0.18, sb + 2.2, f"{sb:.1f}b", ha="center", va="bottom",
                 fontsize=6.7, fontweight="bold", color=C_OURS)

    ax4r = ax4.twinx()
    ax4r.spines["top"].set_visible(False)
    ax4r.spines["right"].set_linewidth(0.75)
    l1 = ax4r.plot(dx + 0.18, on_mb, "-s", color=C_MCPSI, label="Online Comm. (MB)", zorder=4)
    l2 = ax4r.plot(dx + 0.18, wan_s, "--^", color=C_MASCOT, label="WAN-100M (s)", zorder=4)
    ax4r.set_ylim(0, 26.5)
    ax4r.set_yticks([0, 5, 10, 15, 20])
    ax4r.set_ylabel("Online MB / WAN-100M (s)", color="#333333")
    for xi, mb, ws in zip(dx, on_mb, wan_s):
        ax4r.text(xi + 0.18, mb + 0.85, f"{mb:.2f}", ha="center", va="bottom", fontsize=6.5, fontweight="bold", color=C_MCPSI)
        ax4r.text(xi + 0.18, ws - 1.35, f"{ws:.2f}s", ha="center", va="top", fontsize=6.5, color=C_MASCOT)

    # Combined legend in clean top strip above all bars and lines
    h1, lb1 = ax4.get_legend_handles_labels()
    h2, lb2 = ax4r.get_legend_handles_labels()
    ax4.legend(h1 + h2, lb1 + lb2, loc="upper center", ncol=2, frameon=True, framealpha=0.95,
               edgecolor="#CCCCCC", fontsize=6.4, columnspacing=0.8, handlelength=1.4)

    fig.tight_layout(h_pad=1.5, w_pad=1.5)
    save_fig(fig, "fig3_ablations")


# ============================================================================
# FIGURE 4: Cardinality-Invariance & Multi-Thread Stage Breakdown (7.0 x 2.55 in)
# ============================================================================
def plot_fig4(D):
    e4 = D["e4"]
    e6 = D["e6"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.55), gridspec_kw={"width_ratios": [1.12, 1.05]})

    # --- Panel (a): Cardinality-Invariance across |X \cap Y| ---
    ci = e4.get("invariance_lan", e4.get("cardinality_invariance"))
    ovs = [x["overlap"] for x in ci]
    t_s = [x["online_ms"]/1000.0 for x in ci]
    mb  = [x["online_bytes"]/1e6 for x in ci]
    x   = np.arange(len(ovs))

    ax1.bar(x, t_s, width=0.54, color="#B8D4EE", edgecolor=C_OURS, linewidth=0.75,
            label="Online LAN Time (s)", zorder=3)
    ax1.set_ylim(0, 2.35)
    ax1.set_yticks([0, 0.5, 1.0, 1.5])
    ax1.set_xticks(x)
    ax1.set_xticklabels([f"{o:,}" for o in ovs], fontsize=6.9)
    ax1.set_xlabel("Intersection Cardinality $|X \\cap Y|$ ($n = 65{,}536$)")
    ax1.set_ylabel("Online LAN Time (s)", color=C_OURS)
    ax1.tick_params(axis="y", colors=C_OURS)
    ax1.set_title("(a) Strict Cardinality-Invariance ($n = 2^{16}$)")
    style_axes(ax1, ygrid=True)
    for xi, ti in zip(x, t_s):
        ax1.text(xi, ti + 0.04, f"{ti:.2f}s", ha="center", va="bottom", fontsize=6.4, color="#222222")

    ax1r = ax1.twinx()
    ax1r.spines["top"].set_visible(False)
    ax1r.spines["right"].set_linewidth(0.75)
    ax1r.plot(x, mb, "-o", color=C_MCPSI, linewidth=1.8, markersize=4.8,
              label="Online Comm. (14.87 MB)", zorder=4)
    ax1r.set_ylim(4.5, 19.5)
    ax1r.set_yticks([6, 9, 12, 15, 18])
    ax1r.set_ylabel("Online Comm. (MB)", color=C_MCPSI)
    ax1r.tick_params(axis="y", colors=C_MCPSI)
    ax1r.text(3.0, 15.5, "Constant 14.87 MB & 40 rounds across all sizes",
              ha="center", va="bottom", fontsize=6.6, fontweight="bold", color=C_MCPSI)

    h1, lb1 = ax1.get_legend_handles_labels()
    h2, lb2 = ax1r.get_legend_handles_labels()
    ax1.legend(h1 + h2, lb1 + lb2, loc="upper center", ncol=2, frameon=True, framealpha=0.95,
               edgecolor="#CCCCCC", fontsize=6.5, columnspacing=0.9, handlelength=1.4)

    # --- Panel (b): Multi-Thread Scaling & Stage Breakdown (1, 2, 4, 8T LAN) ---
    ths = [x["threads"] for x in e6]
    s4, s5, s6, s7, s8 = [], [], [], [], []
    tot_s = []
    for xitem in e6:
        sample = xitem.get("sample", xitem.get("result"))
        stgs = {s["name"]: s["ms"]/1000.0 for s in sample["alice"]["stages"]}
        med_s = xitem.get("median_online_ms", xitem.get("online_ms"))/1000.0
        raw_sum = sum(stgs[k] for k in ("Stage4_InputHash", "Stage5_RouteWitness", "Stage6_InputProofs", "Stage7_ZeroTest", "Stage8_ReturnDelivery"))
        sc = med_s / raw_sum if raw_sum > 0 else 1.0
        s4.append(stgs["Stage4_InputHash"] * sc)
        s5.append(stgs["Stage5_RouteWitness"] * sc)
        s6.append(stgs["Stage6_InputProofs"] * sc)
        s7.append(stgs["Stage7_ZeroTest"] * sc)
        s8.append(stgs["Stage8_ReturnDelivery"] * sc)
        tot_s.append(med_s)

    tx = np.arange(len(ths))
    s4, s5, s6, s7, s8 = map(np.array, (s4, s5, s6, s7, s8))
    w = 0.50
    ax2.bar(tx, s5, width=w, color=C_OURS,   edgecolor="#222222", linewidth=0.6, label="Stage 5: Route & Lagrange", zorder=3)
    ax2.bar(tx, s7, bottom=s5, width=w, color=C_MCPSI, edgecolor="#222222", linewidth=0.6, label="Stage 7: 5-Layer ZeroTest", zorder=3)
    ax2.bar(tx, s6, bottom=s5+s7, width=w, color=C_GOLD, edgecolor="#222222", linewidth=0.6, label="Stage 6: 3 Poly Proofs", zorder=3)
    ax2.bar(tx, s4+s8, bottom=s5+s7+s6, width=w, color=C_VOLE, edgecolor="#222222", linewidth=0.6, label="Stages 4 & 8: Hash / Return", zorder=3)

    ax2.set_ylim(0, 2.75)
    ax2.set_xticks(tx)
    ax2.set_xticklabels([f"{t}T" for t in ths], fontsize=7.8)
    ax2.set_xlabel("Threads per Party ($n = 65{,}536$, LAN)")
    ax2.set_ylabel("Online Wall-Clock Time (s)")
    ax2.set_title("(b) Thread Scaling & Online Stage Breakdown")
    style_axes(ax2, ygrid=True)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, edgecolor="#CCCCCC", fontsize=6.6)

    for i, (xi, ti) in enumerate(zip(tx, tot_s)):
        top = (s4+s5+s6+s7+s8)[i]
        sp = tot_s[0] / ti
        lbl = f"{ti:.2f}s" if i == 0 else f"{ti:.2f}s\n({sp:.2f}×)"
        ax2.text(xi, max(top, ti) + 0.06, lbl, ha="center", va="bottom",
                 fontsize=6.9, fontweight="bold" if i == len(ths)-1 else "normal",
                 color=C_OURS if i == len(ths)-1 else "#222222")

    fig.tight_layout(w_pad=1.5)
    save_fig(fig, "fig4_invariance_threads")


def main():
    D = load_all()
    plot_fig1(D)
    plot_fig2(D)
    plot_fig3(D)
    plot_fig4(D)
    print(f"All 4 CCS vector figures generated in {FIG}")


if __name__ == "__main__":
    main()
