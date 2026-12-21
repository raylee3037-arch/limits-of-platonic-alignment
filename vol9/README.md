# Volume IX: Private Memory and Three-Way Reactivation

> **Series:** *Limits of Platonic Alignment* (Vol. IX of X · Part II)  
> **中文卷名：** 《柏拉图对齐的边界·卷九：有限悬置与三阶再激活容量》  
> **Author:** Guicong Li (李桂聪)  
> **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf) (30 pp.)  
> **Formal Verification:** Selected results verified in Lean 4.34.0 + Mathlib `5ed29652` — **22 new modules, 134 new declarations** (`0 sorry`, `0` custom axioms)  
> **Series Navigation:** [Series Root](../README.md) · [← Volume VIII](../vol8/README.md) · [Volume X →](../vol10/README.md)

---

## Overview / 卷九导读

Volume IX directly resolves the batch-approximation cliff uncovered at the end of Volume VIII and connects Volume I's tensor-subrank geometry directly to the temporal triad `(Past, Present, Future)`:

- **Universal batch collapse & causal-disclosure recovery (Sections 1–2):** First proves that Volume VIII's approximate collapse (`4n + O(1)`) under a fixed positive batch tolerance holds universally for arbitrary finite sources with uniform independent edge labels. Then proves that once **earlier answers enter the public causal history** at disclosure rate $\theta \in [0,1]$, the exact private-storage gap between the cut-blind $V_4$ and $\mathbb{Z}_4$ worlds is continuously restored at fixed width $m = 3$ and fixed positive tolerance: **`4` vs. `4 + θ` vs. `5` bits/object** (governed by a causal disclosure convex-hull formula).
- **Three-way `(Past, Present, Future)` reactivation capacity (Sections 3–6):** Counts orthogonal products of a past feature and a present feature predicting distinct future features without cross-talk. Establishes a finite post-write reactivation criterion, the exact four-state price table, and the sharp third-channel cross-talk threshold $\varepsilon_0 = \sqrt{(1/2+\sqrt{2})/3} \approx 0.79879$ (`0.42244` bits).
- **ATG collinear spectral rates & fixed-gain phase transitions (Sections 5–7):** In tensor powers, the ATG collinear spectral price ($2\sqrt{N}$ vs. $1+2\sqrt{N}$) determines the exact exponential rate under arbitrary attenuation, whereas fixed gain splits the family into sharp polynomial degrees ($j_D = 2$ vs. $j_R = 1$), and an additive carry-gate pair retains an exponential separation above the sharp gain threshold $\gamma = 1/\sqrt{2}$—all invisible to an equal-weight free decoder predicting the entire future.

## Verification & Build

```powershell
# 1. Rebuild and verify all 5 reference JSON tables (archive, temporal, prices, disclosure, critical)
python -B verify.py

# 2. Rebuild Lean 4.34.0 kernel audit (set MATHLIB_PACKAGES to precompiled Mathlib 5ed29652 packages; see Lean.md)
python -B check_lean.py

# 3. Rebuild monograph PDF from LaTeX sources (30 pp., 0 warnings)
python -B paper/build.py
```

- **Deliverables:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex) · [`Lean.md`](Lean.md) · [`lean-verification.txt`](lean-verification.txt) · [`REPRODUCE.md`](REPRODUCE.md).
