"""Generate supplement vector figure for Volume V (same-spectrum sweep + soft covariance)."""
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = Path(__file__).resolve().parent / "figures"
OUT.mkdir(exist_ok=True)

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

def make_supplements():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 2.75), dpi=300)
    fig.subplots_adjust(wspace=0.33, left=0.09, right=0.98, top=0.85, bottom=0.20)

    # Panel (a): 4-state same-spectrum sweep D_p(t) = 2 t^2 + inset note on frozen spectra
    ts = np.linspace(0.0, 1.0, 300)
    dp = 2.0 * ts ** 2
    ax1.fill_between(ts, 0, dp, color=WASH, alpha=0.85)
    ax1.plot(ts, dp, color=TEAL, linewidth=1.8, label="$D_p(T_\\star, T_t) = 2t^2$")
    ax1.scatter([0.0, 1.0], [0.0, 2.0], color=[TEAL, RUST], s=32, zorder=5)

    ax1.annotate("Endpoint A ($T_A$): $D_p=0$", xy=(0.0, 0.0), xytext=(0.03, 0.55),
                 fontsize=6.6, color=TEAL, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.75))
    ax1.annotate("Endpoint B ($T_B$): $D_p=2$\n(worst-group MSE $= 4$)", xy=(1.0, 2.0), xytext=(0.30, 1.62),
                 fontsize=6.5, color=RUST, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=RUST, lw=0.75))
    ax1.text(0.05, 1.06, "Frozen across all $t\\in[0,1]$:\n$\\sigma(T_\\star)=\\sigma(T_t)=(1,2c,c,0)$\n$\\sigma(T_\\star-T_t)=(c,0,0,-c)$",
             fontsize=6.2, color=INK,
             bbox=dict(facecolor="white", edgecolor=GRAY, boxstyle="round,pad=0.3", alpha=0.95))

    ax1.set_xlabel("Householder reflection parameter $t \\in [0,1]$")
    ax1.set_ylabel("Optimal sign-alignment MSE $D_p$")
    ax1.set_xlim(-0.04, 1.06)
    ax1.set_ylim(-0.10, 2.18)
    ax1.set_title("(a) Same spectra & gap, error sweeps $[0,2]$", fontsize=8.7, fontweight="bold", color=INK, pad=6)
    style_ax(ax1)

    # Panel (b): Soft-covariance shrinkage mismatch vs hard whitening (lambda=1, a1=1/4 fixed)
    a2 = np.linspace(-0.25, 1.0, 400)
    amp = np.sqrt(np.maximum(a2, 0.0))
    err_soft = (0.5 - amp) ** 2  # a1 = 1/4 => sqrt(a1) = 1/2

    ax2.axvspan(-0.25, 0.0, color="#F8EAE6", alpha=0.85, zorder=0)
    ax2.plot(a2, err_soft, color=RUST, linewidth=1.8, label="Soft penalty ($\\lambda=1, a_1=1/4$)")
    ax2.axhline(0.0, color=TEAL, linestyle="--", linewidth=1.2, label="Hard whitening ($D_p=0$, all admissible $a_2$)")

    a_ex = 0.75
    d_ex = 1.0 - math.sqrt(3.0) / 2.0  # 0.133975
    ax2.scatter([0.25, a_ex], [0.0, d_ex], color=[TEAL, RUST], s=28, zorder=5)
    ax2.annotate("$a_2=3/4$: $D_p = 1 - \\sqrt{3}/2 \\approx 0.134$",
                 xy=(a_ex, d_ex), xytext=(0.14, 0.195),
                 fontsize=6.4, color=RUST, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=RUST, lw=0.75))
    ax2.text(-0.232, 0.085, "2nd end\ncollapses\n($f_2^*=0$,\n$D_p=1/4$)", fontsize=5.9, color=RUST, fontweight="bold")

    ax2.set_xlabel("Second-end copy correlation $a_2$")
    ax2.set_ylabel("Fixed-sign MSE $D_p$ ($a_1=1/4$)")
    ax2.set_xlim(-0.25, 1.02)
    ax2.set_ylim(-0.02, 0.295)
    ax2.set_title("(b) Soft-covariance shrinkage mismatch", fontsize=8.7, fontweight="bold", color=INK, pad=6)
    ax2.legend(loc="upper right", fontsize=6.1, frameon=True, facecolor="white", edgecolor=GRAY)
    style_ax(ax2)

    fig.savefig(OUT / "fig_supplements.pdf")
    plt.close(fig)
    print("Generated", OUT / "fig_supplements.pdf")

if __name__ == "__main__":
    make_supplements()
