"""Generate deterministic vector PDF figures for Volume III (005 + 006 + 007)."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

OUT = Path(__file__).resolve().parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)

# Unified Six-Volume Series Palette
INK = "#173146"
TEAL = "#00685E"
RUST = "#9B432C"
SLATE = "#465D70"
RULE = "#BDCBD0"
WASH = "#EAF4F3"
SAND = "#F6EEEA"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "stix",
    "font.size": 8.8,
    "axes.edgecolor": SLATE,
    "axes.linewidth": 0.75,
    "axes.labelcolor": INK,
    "xtick.color": SLATE,
    "ytick.color": SLATE,
    "text.color": INK,
    "pdf.fonttype": 42,
})


def make_tapping() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75), gridspec_kw={"width_ratios": [1.15, 1.0]})

    # Panel (a): Held-out vs dev-transfer vs uniform full-recording dims
    eps = np.array([0.01, 0.05, 0.10, 0.20, 0.30, 0.40, 0.50, 0.60])
    held = np.array([0, 0, 2, 4, 5, 7, 10, 11])
    dev_tr = np.array([0, 0, 2, 3, 4, 6, 7, 9])
    unif_lo = np.array([0, 0, 0, 3, 4, 4, 7, 9])
    unif_hi = np.array([0, 0, 0, 3, 4, 5, 7, 9])

    ax1.plot(eps, held, "-o", color=TEAL, lw=1.8, ms=4.8, label="Impact window (held-out max)")
    ax1.plot(eps, dev_tr, "--s", color=SLATE, lw=1.4, ms=4.2, label="Dev map on held-out")
    ax1.plot(eps, 0.5 * (unif_lo + unif_hi), ":^", color=RUST, lw=1.6, ms=4.8, label="Uniform full recording")
    ax1.vlines(0.40, 4, 5, color=RUST, lw=2.2, alpha=0.8)
    ax1.axvline(0.10, color=RULE, ls="--", lw=0.9, zorder=0)
    ax1.annotate("2 vs. 0 dims\nat $\\varepsilon=0.10$", xy=(0.10, 2.0), xytext=(0.17, 0.7),
                 fontsize=7.8, color=INK, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.9))
    ax1.set_xlabel("Worst-direction MSE budget $\\varepsilon$")
    ax1.set_ylabel("Certified 3-way dimension")
    ax1.set_title("(a) SENS3 tapping across budgets", fontsize=9.2, fontweight="bold", color=INK, pad=6)
    ax1.set_ylim(-0.6, 12.2)
    ax1.grid(axis="y", color=RULE, alpha=0.45, lw=0.5)
    ax1.legend(frameon=False, fontsize=7.3, loc="upper left")

    # Panel (b): Sampling-weight sweep on the exact same 8,000 windows
    weights = [18.0, 34.4, 42.6, 50.8, 91.8]
    dims = [0, 0, 1, 2, 2]
    colors = [RUST, RUST, SLATE, TEAL, TEAL]
    x = np.arange(len(weights))
    bars = ax2.bar(x, dims, width=0.56, color=colors, edgecolor=INK, linewidth=0.6)
    for xi, d in zip(x, dims):
        ax2.text(xi, d + 0.08, str(d), ha="center", va="bottom", fontsize=8.5, fontweight="bold", color=INK)
    ax2.annotate("Avg. proj. $\\lambda_1=0.9056 > 0.9025$,\nyet 0 dims (worst end $\\geq 0.1023$)",
                 xy=(1, 0.05), xytext=(0.15, 1.48), fontsize=7.2, color=RUST,
                 bbox=dict(boxstyle="round,pad=0.25", fc=SAND, ec=RUST, lw=0.6),
                 arrowprops=dict(arrowstyle="->", color=RUST, lw=0.9))
    ax2.set_xticks(x)
    ax2.set_xticklabels([f"{w:.1f}%" for w in weights], fontsize=8)
    ax2.set_xlabel("Weight on contact-centered windows")
    ax2.set_ylabel("Exact certified dims ($\\varepsilon=0.10$)")
    ax2.set_title("(b) Pure reweighting of same 8,000 rows", fontsize=9.2, fontweight="bold", color=INK, pad=6)
    ax2.set_ylim(0, 2.55)
    ax2.set_yticks([0, 1, 2])
    ax2.grid(axis="y", color=RULE, alpha=0.45, lw=0.5)

    for ax in (ax1, ax2):
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)

    fig.tight_layout(w_pad=1.6)
    fig.savefig(OUT / "fig_tapping.pdf")
    plt.close(fig)


def make_gait_gap() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.8), gridspec_kw={"width_ratios": [1.22, 1.0]})

    # Panel (a): Pairwise vs 3-way error on load-confirmed gait (T2, 1,046 steps)
    cats = ["K–F", "F–E", "K–E\n(hardest pair)", "3-way\njoint"]
    d1 = [0.1180, 0.2303, 0.2814, 0.3120]
    d2 = [0.1307, 0.2996, 0.3079, 0.3926]
    x = np.arange(len(cats))
    w = 0.34
    b1 = ax1.bar(x - w / 2, d1, width=w, color=SLATE, edgecolor=INK, lw=0.6, label="1D min error")
    b2 = ax1.bar(x + w / 2, d2, width=w, color=TEAL, edgecolor=INK, lw=0.6, label="2D min error")
    b2[-1].set_facecolor(RUST)
    b1[-1].set_facecolor("#C26A54")
    for idx, (bar1, bar2) in enumerate(zip(b1, b2)):
        h1, h2 = bar1.get_height(), bar2.get_height()
        # Four decimals so 0.2996 is never rounded to 0.300 on the threshold; staggered offsets prevent crowding
        x1 = bar1.get_x() + bar1.get_width() / 2 - (0.06 if idx in (0, 2) else 0.03)
        x2 = bar2.get_x() + bar2.get_width() / 2 + (0.06 if idx in (0, 2) else 0.03)
        dy1 = 0.006 if idx != 2 else 0.004
        dy2 = 0.018 if idx == 0 else (0.012 if idx == 1 else 0.010)
        ax1.text(x1, h1 + dy1, f"{h1:.4f}", ha="center", va="bottom", fontsize=5.7, color=INK,
                 bbox=dict(facecolor="white", edgecolor="none", pad=0.35, alpha=0.88))
        ax1.text(x2, h2 + dy2, f"{h2:.4f}", ha="center", va="bottom", fontsize=5.7, color=INK,
                 bbox=dict(facecolor="white", edgecolor="none", pad=0.35, alpha=0.88))
    ax1.axhline(0.30, color=RUST, ls="--", lw=0.85, alpha=0.8)
    ax1.annotate("$\\varepsilon=0.30$: pairs $\\geq 1$ dim, 3-way $= 0$",
                 xy=(0.25, 0.30), xytext=(-0.42, 0.365),
                 fontsize=6.6, color=RUST, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=RUST, lw=0.75))
    ax1.annotate("2D gap $+0.08475$", xy=(3 + w / 2, 0.415), xytext=(1.50, 0.460),
                 fontsize=7.0, fontweight="bold", color=RUST,
                 arrowprops=dict(arrowstyle="->", color=RUST, lw=0.85))
    ax1.set_xticks(x)
    ax1.set_xticklabels(cats, fontsize=7.8)
    ax1.set_ylabel("Minimum target MSE $D^*$")
    ax1.set_ylim(0, 0.525)
    ax1.set_title("(a) Perturbed gait T2 (1,046 steps)", fontsize=9.1, fontweight="bold", color=INK, pad=6)
    ax1.grid(axis="y", color=RULE, alpha=0.45, lw=0.5)
    ax1.legend(frameon=False, fontsize=7.3, loc="upper left")

    # Panel (b): Decomposition of 006's 40 within-subject transfers (eps=0.30) by 007
    labels = [
        "Passed in 006",
        "Shared sensors + target\n(original fit did not transfer)",
        "Shared sensors only\n(free target required)",
        "Locally infeasible\n(at least 1 half > 0.30)",
    ]
    counts = [4, 18, 2, 16]
    cols = [TEAL, "#4A8F87", SLATE, RUST]
    y = np.arange(len(labels))[::-1]
    ax2.barh(y, counts, height=0.56, color=cols, edgecolor=INK, lw=0.6)
    for yi, cnt in zip(y, counts):
        ax2.text(cnt + 0.45, yi, f"{cnt} / 40", va="center", ha="left", fontsize=8.0, fontweight="bold", color=INK)
    ax2.set_yticks(y)
    ax2.set_yticklabels(labels, fontsize=7.3)
    ax2.set_xlabel("Directed transfers")
    ax2.set_xlim(0, 24.0)
    ax2.set_title("(b) Outcomes of 40 transfers", fontsize=9.1, fontweight="bold", color=INK, pad=6)
    ax2.grid(axis="x", color=RULE, alpha=0.45, lw=0.5)

    for ax in (ax1, ax2):
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)

    fig.tight_layout(w_pad=1.5)
    fig.savefig(OUT / "fig_gait_gap.pdf")
    plt.close(fig)


def make_obstruction() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75), gridspec_kw={"width_ratios": [1.18, 1.0]})

    # Panel (a): 4-env, 3-view binary sharing matrix
    cols = ["$S_1$", "$S_2$", "$S_3$", "$S_4$", "$B_{12}$", "$B_{13}$", "$B_{23}$"]
    rows = ["Env 1", "Env 2", "Env 3", "Env 4"]
    ax1.set_xlim(0, len(cols))
    ax1.set_ylim(0, len(rows))
    for r in range(4):
        for c in range(7):
            y = 3 - r
            if c < 4:
                is_priv = (c == r)
                fc = RUST if is_priv else TEAL
                txt = "Priv" if is_priv else "All 3"
            else:
                fc = SLATE
                txt = "Pair"
            ax1.add_patch(Rectangle((c + 0.06, y + 0.08), 0.88, 0.84, facecolor=fc, edgecolor="white", lw=1.0))
            ax1.text(c + 0.5, y + 0.5, txt, ha="center", va="center", color="white", fontsize=7.2, fontweight="bold")
    ax1.set_xticks(np.arange(7) + 0.5)
    ax1.set_xticklabels(cols, fontsize=8.0)
    ax1.set_yticks(np.arange(4) + 0.5)
    ax1.set_yticklabels(rows[::-1], fontsize=8.0)
    ax1.tick_params(length=0)
    for sp in ax1.spines.values():
        sp.set_visible(False)
    ax1.set_title("(a) 4-environment, 3-view bit sharing", fontsize=9.2, fontweight="bold", color=INK, pad=8)

    # Panel (b): Exact nonlinear error thresholds
    regimes = [
        "3 envs\n(all 3)",
        "2 views\n(free)",
        "All pairs\n(shared)",
        "4 envs\n(all 3)",
        "3-env 3v\n($r=\\ell=2$)",
    ]
    vals = [
        0.0,
        0.0,
        2 - 2 * np.sqrt(7 / 8),
        2 - 2 * np.sqrt(5 / 6),
        2 - 2 * np.sqrt(7) / 3,
    ]
    bar_cols = [TEAL, TEAL, SLATE, RUST, "#6E2F20"]
    x = np.arange(len(regimes))
    ax2.bar(x, vals, width=0.56, color=bar_cols, edgecolor=INK, lw=0.6)
    for xi, v in zip(x, vals):
        ax2.text(xi, v + 0.008, f"{v:.4f}" if v > 0 else "0", ha="center", va="bottom",
                 fontsize=7.2, fontweight="bold", color=INK)
    ax2.axhspan(0.13, 0.17, color=WASH, zorder=0)
    ax2.annotate("$\\varepsilon \\in [0.13, 0.17]$:\npairs OK, 3-way fails",
                 xy=(0.95, 0.15), xytext=(-0.38, 0.205),
                 fontsize=6.9, color=TEAL, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec=TEAL, lw=0.6),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.8))
    ax2.set_xticks(x)
    ax2.set_xticklabels(regimes, fontsize=7.0)
    ax2.set_ylabel("Exact nonlinear floor $D_*$")
    ax2.set_ylim(0, 0.285)
    ax2.set_title("(b) Exact irreducible nonlinear floors", fontsize=9.2, fontweight="bold", color=INK, pad=8)
    ax2.grid(axis="y", color=RULE, alpha=0.45, lw=0.5)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)

    fig.tight_layout(w_pad=1.5)
    fig.savefig(OUT / "fig_obstruction.pdf")
    plt.close(fig)


def make_20cells() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.9), gridspec_kw={"width_ratios": [1.08, 1.15]})

    # Panel (a): D_loc <= D_sens <= D_fix ladder across 5 groupings
    groups = ["2 pooled\ngroups", "7 local\nsubjects", "10\nsubjects", "20 alt.\nhalves", "20 seq.\nhalves"]
    d_loc = [0.3432, 0.2895, 0.4151, 0.3946, 0.4030]
    d_sens = [0.3439, 0.3150, 0.4278, 0.4320, 0.4454]
    d_fix = [0.3449, 0.3371, 0.4367, 0.4440, 0.4641]
    y = np.arange(len(groups), dtype=float)
    y_loc  = y.copy()
    y_sens = y.copy()
    y_fix  = y.copy()
    # Slight vertical offset on row 0 so 0.3432, 0.3439, 0.3449 are visibly separated
    y_loc[0]  -= 0.16
    y_fix[0]  += 0.16
    for yi, a, b, c in zip(y, d_loc, d_sens, d_fix):
        ax1.plot([a, c], [yi, yi], color=RULE, lw=2.0, zorder=1)
    ax1.scatter(d_loc, y_loc, color=TEAL, s=34, zorder=3, label="$D_{\\mathrm{loc}}$ (per-cell)")
    ax1.scatter(d_sens, y_sens, color=SLATE, marker="s", s=30, zorder=3, label="$D_{\\mathrm{sens}}$ (shared sensors)")
    ax1.scatter(d_fix, y_fix, color=RUST, marker="D", s=30, zorder=3, label="$D_{\\mathrm{fix}}$ (fixed target)")
    ax1.text(0.352, 0.0, "0.3432,\n0.3439,\n0.3449", va="center", ha="left", fontsize=5.9, color=INK)
    ax1.axvline(0.44, color=SLATE, ls=":", lw=0.8)
    ax1.axvline(0.46, color=RUST, ls=":", lw=0.8)
    ax1.set_yticks(y)
    ax1.set_yticklabels(groups, fontsize=7.6)
    ax1.set_xlabel("Certified 1D minimum MSE")
    ax1.set_xlim(0.27, 0.488)
    ax1.set_ylim(-0.55, 4.55)
    ax1.set_title("(a) Reuse hierarchy across groupings", fontsize=9.2, fontweight="bold", color=INK, pad=6)
    ax1.grid(axis="x", color=RULE, alpha=0.45, lw=0.5)
    ax1.legend(frameon=False, fontsize=7.1, loc="upper left")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)

    # Panel (b): Minimal conflicts across the 9 active cells
    cells = ["o02R", "o66L", "o76R", "o02L", "o03R", "o15R", "o76L", "o87L", "o87R"]
    conflicts = [
        ("Free 0.44 (3)",  [1, 1, 1, 0, 0, 0, 0, 0, 0]),
        ("Fix #1 (6)",     [1, 1, 1, 1, 1, 0, 0, 0, 1]),
        ("Fix #2 (6)",     [1, 1, 1, 1, 0, 1, 0, 0, 1]),
        ("Fix #3 (6)",     [1, 1, 1, 1, 0, 0, 1, 0, 1]),
        ("Fix #4 (6)",     [1, 1, 1, 0, 0, 1, 1, 0, 1]),
        ("Fix #5 (6)",     [1, 1, 1, 0, 0, 1, 0, 1, 1]),
        ("Fix #6 (7)",     [1, 1, 1, 1, 0, 1, 1, 1, 0]),
    ]
    n_rows = len(conflicts)
    ax2.set_xlim(0, len(cells))
    ax2.set_ylim(0, n_rows)
    for r, (name, mask) in enumerate(conflicts):
        y0 = n_rows - 1 - r
        for c, val in enumerate(mask):
            if val:
                fc = RUST if c < 3 else (TEAL if r == 0 else SLATE)
            else:
                fc = "#F3F6F7"
            ax2.add_patch(Rectangle((c + 0.08, y0 + 0.12), 0.84, 0.76, facecolor=fc, edgecolor="white", lw=0.8))
    ax2.axvline(3.0, color=RUST, lw=1.2, ls="--")
    ax2.set_xticks(np.arange(len(cells)) + 0.5)
    ax2.set_xticklabels(cells, fontsize=7.0, rotation=32, ha="right")
    ax2.set_yticks(np.arange(n_rows) + 0.5)
    ax2.set_yticklabels([c[0] for c in conflicts][::-1], fontsize=7.2)
    ax2.tick_params(length=0)
    for sp in ax2.spines.values():
        sp.set_visible(False)
    ax2.set_title("(b) Minimal conflicts", fontsize=9.2, fontweight="bold", color=INK, pad=6)

    fig.tight_layout(w_pad=1.4)
    fig.savefig(OUT / "fig_20cells.pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_tapping()
    make_gait_gap()
    make_obstruction()
    make_20cells()
    print("Generated 4 vector PDF figures in", OUT)
