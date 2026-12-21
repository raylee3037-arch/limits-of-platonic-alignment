# Volume VIII: When Similarity Changes

> **Series:** *Limits of Platonic Alignment* (Vol. VIII of X · Part II)  
> **中文卷名：** 《柏拉图对齐的边界·卷八：当相似性随问题改变——多关系下的悬置与单正交对齐》  
> **Author:** Guicong Li (李桂聪)  
> **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf) (73 pp.)  
> **Formal Verification:** Selected results verified in Lean 4.34.0 + Mathlib `5ed29652` — **60 new modules, 341 new declarations** (+ 6 prior dependency modules; 66 modules / 380 declarations total; `0 sorry`, `0` custom axioms)  
> **Series Navigation:** [Series Root](../README.md) · [← Volume VII](../vol7/README.md) · [Volume IX →](../vol9/README.md)

---

## Overview / 卷八导读

An elephant resembles a rat in colour; an apple resembles the rat in size (*Debates of the Platonic Representation Hypothesis*, Figure 4). Building on Volume VII's separation between private control state and public training logs, Volume VIII distinguishes three distinct objects—a **single static distance table**, a **family of conditional readouts**, and **one fixed orthogonal calibration** $Q_d \in \mathrm{O}(m)$ across independently trained models—and establishes exact memory and geometric boundaries across changing relations:

- **Single static table vs. real human judgments (Section 2 & Appendix A):** An orthogonal change of coordinates cannot reverse a strict pairwise distance comparison; a conditional readout can, even with a scalar encoder. On real human perceptual judgments (TPIPS odd-one-out), any single static similarity table incurs at least **`6,082 / 17,538`** forced errors (exact chromatic number **`11`** tables; **`5`** on unanimous items). *(Raw third-party human datasets are not redistributed here; see [`REPRODUCE.md`](REPRODUCE.md).)*
- **Two-request alignment & early-write tradeoff (Sections 3–7):** Characterizes when *every* population optimum of hard-whitened JEPAs preserves multiple relations in one common frame. Full object access can align all models onto the *wrong* directions; with different pairing laws, equality of two orthogonal polar factors governs calibration. Before the question arrives, a three-object system requires `3` private states instead of `2`, with sharp early-write angular thresholds `15.48° / 16.68° / 20.45°`.
- **Cut-blind suspension pricing & full-spectrum blindness (Sections 8–10):** Two four-site worlds ($V_4$ vs. $\mathbb{Z}_4$) match every proper marginal and every bipartition cut spectrum yet demand **`4n` vs. `5n` private bits** before the request (saving one bit in the cyclic world incurs $(1+o(1))6^{-n}$ squared posterior discrepancy). Under a fixed positive tolerance on the *entire* batch frame, both collapse to **`4n + O(1)`**—motivating Volume IX's causal-disclosure analysis. A separate five-site pair matches even the full `150×150` training spectrum while giving opposite answers on fixed $O(2)$ alignment; for directional comparisons, $\lceil nm/2\rceil$ bridges enforce one frame with $\sqrt{\delta}$ near-optimal stability.

## Verification & Build

```powershell
# 1. Run bundled offline audit (links, PDF/figure checks, Lean inventory, exact rational/symbolic checks)
python -B verify.py

# 2. Rebuild Lean 4.34.0 kernel audit (set MATHLIB_PACKAGES to precompiled Mathlib 5ed29652 packages; see Lean.md)
python -B check_lean.py

# 3. Rebuild monograph PDF from LaTeX sources (73 pp., 0 warnings)
python -B paper/build.py
```

- **Deliverables:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex) · [`Lean.md`](Lean.md) · [`lean-verification.txt`](lean-verification.txt) · [`REPRODUCE.md`](REPRODUCE.md).
