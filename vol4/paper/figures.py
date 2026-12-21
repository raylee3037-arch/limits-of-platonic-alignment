"""Generate four publication-grade vector figures for Volume IV (008 + 009)."""
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

OUT = Path(__file__).resolve().parent / "figures"
OUT.mkdir(exist_ok=True)

# Unified Six-Volume Series Palette
INK   = "#173146"
TEAL  = "#00685E"
RUST  = "#9B432C"
SLATE = "#465D70"
GRAY  = "#BDCBD0"
WASH  = "#EAF4F3"
GOLD  = "#B8862B"

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.edgecolor": SLATE,
    "axes.linewidth": 0.7,
    "axes.labelcolor": INK,
    "xtick.color": SLATE,
    "ytick.color": SLATE,
    "text.color": INK,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

def style_ax(ax):
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(True, linestyle=":", linewidth=0.45, color=GRAY, alpha=0.8)
    ax.set_axisbelow(True)

# ---------------------------------------------------------------------------
# Figure 1: Unknown-memory switch envelopes (008) & downstream gating (009)
# ---------------------------------------------------------------------------
def make_switch_bounds():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75), dpi=300)
    fig.subplots_adjust(wspace=0.33, left=0.09, right=0.98, top=0.86, bottom=0.20)

    # Panel (a): Finite-sample Hoeffding envelopes from 008 calibrate.py table
    labels = ["$10^2$", "$10^4$", "$10^5$", "$10^7$", "Exact"]
    lows   = [0.000000, 0.049882, 0.054619, 0.056555, 0.056769]
    highs  = [0.513918, 0.325164, 0.307222, 0.299557, 0.298698]
    xs = np.arange(len(labels))

    for i, (lo, hi) in enumerate(zip(lows, highs)):
        col = TEAL if i == len(labels) - 1 else SLATE
        ax1.plot([i, i], [lo, hi], color=col, linewidth=3.2 if i == 4 else 2.2, solid_capstyle="round")
        ax1.scatter([i, i], [lo, hi], color=col, s=22, zorder=4)

    # Reference lines: independence 0.260615, budgets 0.28 and 0.30
    ax1.axhline(0.260615, color=GOLD, linestyle=":", linewidth=1.15)
    ax1.axhline(0.28, color=RUST, linestyle="--", linewidth=1.0)
    ax1.axhline(0.30, color=TEAL, linestyle="-.", linewidth=1.0)

    ax1.text(0.14, 0.224, "Indep. (0.2606)", fontsize=6.5, color=GOLD, fontweight="bold",
             bbox=dict(facecolor="white", edgecolor="none", pad=0.8, alpha=0.88))
    ax1.text(2.18, 0.342, "$\\varepsilon=0.30$ (all pass)", fontsize=6.5, color=TEAL, fontweight="bold")
    ax1.annotate("$\\varepsilon=0.28$ (ambiguous)", xy=(2.5, 0.28), xytext=(1.25, 0.415),
                 fontsize=6.5, color=RUST, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=RUST, lw=0.75))
    ax1.annotate("Exact [0.0568, 0.2987]", xy=(4, 0.0568), xytext=(1.15, 0.088),
                 fontsize=6.5, color=INK,
                 bbox=dict(facecolor="white", edgecolor="none", pad=1.0, alpha=0.90),
                 arrowprops=dict(arrowstyle="->", color=INK, lw=0.75))

    ax1.set_xticks(xs)
    ax1.set_xticklabels(labels)
    ax1.set_xlabel("Samples per batch $n$ ($\\alpha=0.05$)")
    ax1.set_ylabel("Feasible error $D$")
    ax1.set_ylim(-0.02, 0.56)
    ax1.set_title("(a) Unknown-memory envelopes (008)", fontsize=8.8, fontweight="bold", color=INK, pad=6)
    style_ax(ax1)

    # Panel (b): Downstream gate a = P(Y_2=1, V <= 1/2) vs S_low(a) (009 Prop 6)
    a_vals = np.linspace(0.25, 0.50, 400)
    x_vals = 4.0 * a_vals - 1.0
    s_low = np.where(
        x_vals <= 1.0 / math.sqrt(3.0),
        (1.0 - x_vals) ** 2 / (5.0 + 9.0 * x_vals ** 2 - (6.0 + 4.0 * math.sqrt(3.0)) * x_vals),
        1.0 / 3.0
    )
    t_cut = (2.0 * (1.0 - 0.28 / 2.0) ** 2 - 1.0) ** 2  # 0.22963264
    a_star = 0.29866883071315437

    ax2.axvspan(a_star, 0.50, color=WASH, alpha=0.95, zorder=0)
    ax2.plot(a_vals, s_low, color=INK, linewidth=1.8, label="$S_{\\mathrm{low}}(a)$")
    ax2.axhline(t_cut, color=RUST, linestyle="--", linewidth=1.05, label="$t=0.2296$ ($\\varepsilon=0.28$)")
    ax2.axvline(a_star, color=TEAL, linestyle=":", linewidth=1.05)
    ax2.scatter([a_star], [t_cut], color=RUST, s=26, zorder=5)

    ax2.text(0.355, 0.242, "Certified feasible\n($a \\geq a_*$)", fontsize=6.9, color=TEAL, fontweight="bold")
    ax2.annotate("$a_*=0.2987$", xy=(a_star, t_cut), xytext=(0.258, 0.286),
                 fontsize=6.8, color=RUST, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=RUST, lw=0.75))
    ax2.text(0.262, 0.178, "Opposite worlds\nstill feasible", fontsize=6.5, color=SLATE)

    ax2.set_xlabel("Gate probability $a$")
    ax2.set_ylabel("Worst-case score $S_{\\mathrm{low}}(a)$")
    ax2.set_xlim(0.248, 0.502)
    ax2.set_ylim(0.170, 0.358)
    ax2.set_title("(b) Downstream gate certificate (009)", fontsize=8.8, fontweight="bold", color=INK, pad=6)
    ax2.legend(loc="lower right", fontsize=6.6, frameon=True, facecolor="white", edgecolor=GRAY)
    style_ax(ax2)

    fig.savefig(OUT / "fig_switch_bounds.pdf")
    plt.close(fig)

# ---------------------------------------------------------------------------
# Figure 2: Periodic phase-grid aliasing (008) & Chebyshev pulse tradeoff (009)
# ---------------------------------------------------------------------------
def make_grid_and_pulses():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75), dpi=300)
    fig.subplots_adjust(wspace=0.34, left=0.09, right=0.98, top=0.86, bottom=0.20)

    # Panel (a): Max bin amplitude for j=2 across M=2,3,4,5 (unshifted vs staggered)
    Ms = np.array([2, 3, 4, 5])
    def max_bin_amp(M, j, staggered=False):
        th = 2.0 * math.pi * j / M
        ds = [0.0, th / 2.0] if staggered else [0.0]
        best = 0.0
        for d in ds:
            for b in range(M):
                q = abs(M / (2.0 * math.pi * j) * (math.sin((b + 1) * th + d) - math.sin(b * th + d)))
                best = max(best, q)
        return best

    u_amp = [max_bin_amp(m, 2, False) for m in Ms]
    s_amp = [max_bin_amp(m, 2, True)  for m in Ms]
    w = 0.34
    x = np.arange(len(Ms))
    b1 = ax1.bar(x - w / 2, u_amp, width=w, color=RUST, edgecolor=INK, linewidth=0.5, label="Single grid ($M \\nmid 2j$)")
    b2 = ax1.bar(x + w / 2, s_amp, width=w, color=TEAL, edgecolor=INK, linewidth=0.5, label="Staggered ($M \\nmid j$)")

    # Highlight M=4 zero bar clearly
    ax1.annotate("0 (aliased:\n$4 \\mid 2\\cdot 2$)", xy=(2 - w / 2, 0.02), xytext=(1.52, 0.52),
                 fontsize=6.5, color=RUST, fontweight="bold", ha="center",
                 arrowprops=dict(arrowstyle="->", color=RUST, lw=0.8))
    ax1.annotate("3 bins work", xy=(1 - w / 2, u_amp[1]), xytext=(0.35, 0.72),
                 fontsize=6.6, color=INK, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=INK, lw=0.75))

    ax1.set_xticks(x)
    ax1.set_xticklabels([f"$M={m}$" for m in Ms])
    ax1.set_ylabel("Peak bin signal $\\max_b |q_{2,b}|$ ($j=2$)")
    ax1.set_xlabel("Phase-grid bin count $M$ ($J=\\{1,2\\}$)")
    ax1.set_ylim(0, 1.05)
    ax1.set_title("(a) Phase-grid aliasing & staggering (008)", fontsize=8.8, fontweight="bold", color=INK, pad=6)
    ax1.legend(loc="upper left", fontsize=6.5, frameon=True, facecolor="white", edgecolor=GRAY)
    style_ax(ax1)

    # Panel (b): Imperfect reset (009 Thm 14): depth-2 vs fixed-depth-4 pair counts (log10)
    alphas = ["10", "5", "1"]
    lb_d2  = [132029270, 214618373, 417278169]
    ub_d2  = [981740339, 1277273629, 1963480678]
    ub_f4  = [24271, 31578, 48542]
    xa = np.arange(len(alphas))
    wb = 0.25

    ax2.bar(xa - wb, lb_d2, width=wb, color=RUST, edgecolor=INK, linewidth=0.5, label="Depth $\\leq 2$ adaptive LB")
    ax2.bar(xa,      ub_d2, width=wb, color=GOLD, edgecolor=INK, linewidth=0.5, label="Depth $\\in\\{1,2\\}$ UB")
    ax2.bar(xa + wb, ub_f4, width=wb, color=TEAL, edgecolor=INK, linewidth=0.5, label="Fixed depth $4$ UB")

    ax2.set_yscale("log")
    ax2.set_ylim(1e3, 8e12)
    ax2.text(1 - wb - 0.02, lb_d2[1] * 1.9, "214.6M", fontsize=6.2, color=RUST, ha="center", fontweight="bold")
    ax2.text(1 + wb, ub_f4[1] * 1.7, "31.6k", fontsize=6.2, color=TEAL, ha="center", fontweight="bold")
    ax2.annotate("$>6{,}796\\times$ fewer", xy=(1 + wb, ub_f4[1] * 4.5), xytext=(1.68, 2.2e6),
                 fontsize=6.3, color=INK, fontweight="bold", ha="center",
                 bbox=dict(facecolor="white", edgecolor=GRAY, boxstyle="round,pad=0.2", alpha=0.92),
                 arrowprops=dict(arrowstyle="->", color=INK, lw=0.75))

    ax2.set_xticks(xa)
    ax2.set_xticklabels([f"$\\alpha={a}\\%$" for a in alphas])
    ax2.set_xlabel("Worst-case error budget $\\alpha$ ($a=1/2$, $\\gamma=1/32$)")
    ax2.set_ylabel("Required trial pairs (log scale)")
    ax2.set_title("(b) Reset depth vs. total work (009)", fontsize=8.8, fontweight="bold", color=INK, pad=6)
    ax2.legend(loc="upper left", ncol=1, fontsize=5.9, frameon=True, facecolor="white", edgecolor=GRAY)
    style_ax(ax2)

    fig.savefig(OUT / "fig_grid_and_pulses.pdf")
    plt.close(fig)

# ---------------------------------------------------------------------------
# Figure 3: 8-port lookahead vs greedy (009 Thm 10) & 4-world minimax curve
# ---------------------------------------------------------------------------
def make_active_ports():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75), dpi=300)
    fig.subplots_adjust(wspace=0.33, left=0.09, right=0.98, top=0.86, bottom=0.22)

    # Panel (a): 8-port shutter first action comparison
    acts = ["Read addr.\nbit", "Open\nshutter", "Read\ndistractor"]
    imm_lbl = [0.000, 0.125, 0.000]
    term_h  = [0.000, 0.875, 0.500]
    opt_err = [0.000, 0.4375, 0.250]
    xa = np.arange(len(acts))
    wb = 0.25

    ax1.bar(xa - wb, imm_lbl, width=wb, color=GOLD, edgecolor=INK, linewidth=0.5, label="Immediate label MI (bit)")
    ax1.bar(xa,      term_h,  width=wb, color=SLATE, edgecolor=INK, linewidth=0.5, label="Terminal label entropy (bit)")
    ax1.bar(xa + wb, opt_err, width=wb, color=RUST, edgecolor=INK, linewidth=0.5, label="Optimal worst-case error")

    ax1.text(0, 0.08, "0 MI $\\Rightarrow$\n0% error", fontsize=6.5, color=TEAL, fontweight="bold", ha="center")
    ax1.text(1 + wb + 0.09, 0.465, "43.75%", fontsize=6.2, color=RUST, fontweight="bold", ha="center")
    ax1.text(2 + wb + 0.08, 0.275, "25.0%", fontsize=6.2, color=RUST, fontweight="bold", ha="center")
    ax1.text(2.0, 0.56, "State MI = 3 bit", fontsize=6.0, color=SLATE, fontweight="bold", ha="center")

    ax1.set_xticks(xa)
    ax1.set_xticklabels(acts, fontsize=7.6)
    ax1.set_ylabel("Bits / error probability")
    ax1.set_xlim(-0.52, 2.58)
    ax1.set_ylim(0, 1.32)
    ax1.set_title("(a) 8-port lookahead vs. greedy (009)", fontsize=8.8, fontweight="bold", color=INK, pad=6)
    ax1.legend(loc="upper left", fontsize=6.0, frameon=True, facecolor="white", edgecolor=GRAY)
    style_ax(ax1)

    # Panel (b): Exact rational adaptive vs planned minimax risk on 4-world instance (009 §5.5)
    ns      = np.array([1, 2, 4, 6, 8, 10, 12])
    planned = np.array([0.49852507, 0.49703288, 0.49488463, 0.49388257, 0.49307485, 0.49219136, 0.49140229])
    adapt   = np.array([0.49852507, 0.49703288, 0.49467891, 0.49360894, 0.49271493, 0.49184430, 0.49105461])
    gain_bp = (planned - adapt) * 10000.0  # basis points (0.01%)

    ax2.plot(ns, planned * 100, "o--", color=SLATE, linewidth=1.4, markersize=4.2, label="Non-adaptive minimax")
    ax2.plot(ns, adapt * 100,   "s-",  color=TEAL,  linewidth=1.6, markersize=4.4, label="Adaptive minimax")
    ax2.fill_between(ns, adapt * 100, planned * 100, color=WASH, alpha=0.9)

    ax2.annotate("Max gap: 0.036 pp\n(exact rational LP)", xy=(8, 49.289), xytext=(5.5, 49.68),
                 fontsize=6.6, color=INK, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=INK, lw=0.75))

    ax2.set_xlabel("Paired trials $n$ ($Z_{11}, Z_{22}, Z_{12}$ menu)")
    ax2.set_ylabel("Worst-case error (%)")
    ax2.set_xticks(ns)
    ax2.set_ylim(49.02, 49.95)
    ax2.set_title("(b) Exact minimax risk on 4 worlds (009)", fontsize=8.8, fontweight="bold", color=INK, pad=6)
    ax2.legend(loc="lower left", fontsize=6.5, frameon=True, facecolor="white", edgecolor=GRAY)
    style_ax(ax2)

    fig.savefig(OUT / "fig_active_ports.pdf")
    plt.close(fig)

# ---------------------------------------------------------------------------
# Figure 4: Gait temporal-link counts (008) & active 37-group dispatch (009)
# ---------------------------------------------------------------------------
def make_gait_active():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75), dpi=300)
    fig.subplots_adjust(wspace=0.33, left=0.09, right=0.98, top=0.86, bottom=0.20)

    # Panel (a): 008 gait 8-level, eps=0.45, K-overlap decisive subsets by link count k
    ks     = np.arange(0, 9)
    total  = np.array([1, 8, 28, 56, 70, 56, 28, 8, 1])
    code_d = np.array([0, 0, 0,  8, 55, 56, 28, 8, 1])
    jnt_d  = np.array([0, 0, 0, 20, 70, 56, 28, 8, 1])
    w = 0.36

    ax1.bar(ks - w / 2, 100.0 * code_d / total, width=w, color=SLATE, edgecolor=INK, linewidth=0.45, label="K-only (code)")
    ax1.bar(ks + w / 2, 100.0 * jnt_d / total,  width=w, color=TEAL,  edgecolor=INK, linewidth=0.45, label="Joint trajectories")

    ax1.annotate("20/56 vs 8/56\n(+12 joint-only)", xy=(3 + w / 2, 100.0 * 20 / 56), xytext=(-0.30, 44),
                 fontsize=6.2, color=TEAL, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.8))
    ax1.text(4.24, 102.2, "70/70", fontsize=6.4, color=TEAL, ha="center", fontweight="bold")

    ax1.set_xticks(ks)
    ax1.set_yticks([0, 20, 40, 60, 80, 100])
    ax1.set_xlabel("Retained adjacent temporal links $k$ (of 8)")
    ax1.set_ylabel("Decisive subsets (%)")
    ax1.set_ylim(0, 111)
    ax1.set_title("(a) Gait temporal-link resolution (008)", fontsize=8.8, fontweight="bold", color=INK, pad=6)
    ax1.legend(loc="upper left", fontsize=5.8, handlelength=1.4, frameon=True, facecolor="white", edgecolor=GRAY)
    style_ax(ax1)

    # Panel (b): 009 exact o03R dispatch curve (planned 37 groups / 179 bits vs offline 20 groups / 112 bits)
    planned_pts = [
        (0, 14797), (2, 14797), (9, 14741), (13, 14741), (15, 14741), (17, 14741), (20, 14741),
        (22, 14731), (30, 14708), (32, 14708), (34, 14708), (38, 14691), (40, 14691), (43, 14682),
        (48, 14682), (57, 14673), (60, 14664), (67, 14649), (71, 14647), (76, 14639), (79, 14639),
        (87, 14625), (89, 14621), (91, 14617), (94, 14617), (100, 14609), (107, 14604), (116, 14589),
        (122, 14587), (128, 14580), (132, 14580), (140, 14574), (148, 14565), (154, 14564),
        (158, 14561), (165, 14561), (172, 14558), (179, 14550)
    ]
    offline_pts = [
        (0, 14797), (7, 14741), (9, 14731), (17, 14708), (21, 14691), (24, 14682), (33, 14673),
        (36, 14664), (43, 14649), (48, 14641), (56, 14627), (58, 14623), (60, 14619), (66, 14611),
        (75, 14596), (81, 14589), (89, 14580), (96, 14572), (104, 14562), (107, 14557), (112, 14552)
    ]
    px, py = zip(*planned_pts)
    ox, oy = zip(*offline_pts)

    ax2.step(px, py, where="post", color=INK, linewidth=1.6, label="Planned dispatch (37 grps, 179 b)")
    ax2.step(ox, oy, where="post", color=TEAL, linestyle="--", linewidth=1.4, label="Post-hoc optimum (20 grps, 112 b)")
    ax2.axhline(14553, color=RUST, linestyle=":", linewidth=1.2, label="Pass threshold $c_e = 14{,}553$")
    ax2.scatter([179, 112], [14550, 14552], color=[INK, TEAL], s=24, zorder=5)

    ax2.annotate("14,550 < 14,553\n(stop at 179 b)", xy=(179, 14550), xytext=(116, 14625),
                 fontsize=6.5, color=INK, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=INK, lw=0.75))
    ax2.text(3, 14536, "Full table = 12,577 bits", fontsize=6.4, color=SLATE)

    ax2.set_xlabel("Cumulative queried bits on $\\mathtt{o03R}$ (F$\\to$E, bin $\\geq 4$)")
    ax2.set_ylabel("Max feasible integer score $H_{\\max}$")
    ax2.set_xlim(-3, 192)
    ax2.set_ylim(14526, 14820)
    ax2.set_title("(b) Active gait archive dispatch (009)", fontsize=8.8, fontweight="bold", color=INK, pad=6)
    ax2.legend(loc="upper right", fontsize=6.0, frameon=True, facecolor="white", edgecolor=GRAY)
    style_ax(ax2)

    fig.savefig(OUT / "fig_gait_active.pdf")
    plt.close(fig)

if __name__ == "__main__":
    make_switch_bounds()
    make_grid_and_pulses()
    make_active_ports()
    make_gait_active()
    print("Generated 4 vector figures in", OUT)
