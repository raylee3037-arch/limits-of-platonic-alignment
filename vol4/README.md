# Volume IV: Passive Identifiability, Active Observation, and Minimal Physical Intervention

> **Series:** *Limits of Platonic Alignment: Multi-Site Blindness, Physical Identifiability, and JEPA Training Dynamics* (Vol. IV of VI)  
> **中文卷名：** 《柏拉图对齐的边界·卷四：被动可识别性、主动观测与最小物理干预》  
> **Author:** Guicong Li (李桂聪)  
> **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf) (29 pp.)  
> **Formal Verification:** Selected results verified in Lean 4.34.0 + Mathlib `5ed29652` — **25 new modules, 149 new declarations** (+ 4 reused `PhysicalID` copies; `0 sorry`, `0` custom axioms)  
> **Series Navigation:** [Series Root](../README.md) · [← Volume III](../vol3/README.md) · [Volume V →](../vol5/README.md)

---

## Overview / 卷四导读

Volume IV separates whether a physical world *admits* a reusable cross-environment common readout from whether a fixed passive or active experimental protocol can *certify* it from finite records.

- **Part I — Passive Identifiability (`lean/passive/`, source `008`):**
  - Logical identifiability, minimal deterministic hitting-set menus, and fixed-budget minimax risk $R^*=(1-d)/2$ (finite $\ell^1$ and dominated continuous $L^1$); sharp separation between finite-alphabet i.i.d. identifiability and dominated continuous-distribution obstructions (with explicit total-variation and frequency-aliasing counterexamples).
  - Apparatus parameter orbits (site-calibrated Gács–Körner union graph after aligning per-site reference frames, binary response hulls, Leinster metric magnitude for reset thresholds), explicit full reference readability on $L^2_0([0,1])$ (single-environment counterexample `0` vs. `0.223852`), unknown-memory quantifier swap, sharp interval bounds (`[0.056769, 0.298698]`), explicit 3-site copositivity cutoff $x_{\mathrm{req}}$, and 20-cell gait temporal-link consistency (`20/56` vs. `8/56` at 3 links; Dana L. Lorenz & Antonie J. van den Bogert perturbed-walking dataset).
- **Part II — Active Observation & Minimal Physical Intervention (`lean/active/`, source `009`):**
  - Stateful zero-error backward reachability $W_{n+1}(U,B)$, noisy active minimax duality $R_B=(1-d_B)/2$, and continuous-source revisit identifiability ($\mathcal{L}_-\cap\mathcal{L}_+=\varnothing$, sharp blind-spot bound $b<2\gamma$, plus bare same-source flag counterexample $T_-=1/6$ vs. $T_+=1/2$).
  - Destructive $\operatorname{do}(V=v)$ trap vs. Blackwell-optimal downstream veto gating (`102` / `321` exact trials at $5\%$ risk), 3 necessary second-order entries $(Z_{11},Z_{22},Z_{12})$, forced single-summary kernel, 1-bit parity partitions, Lipschitz binning, and three-regime minimax sample complexity.
  - Imperfect memory refresh via Chebyshev extremal polynomials ($d\,\mathsf{T}_K(2/a-1)>P+N$) and the depth-versus-total-work inversion ($214{,}618{,}373$ adaptive lower bound at depth $\le 2$ vs. $31{,}578$ sufficient pairs at fixed depth $4$).
  - 8-port lookahead active inference ($0\%$ vs. $43.75\%$/$25\%$ greedy risk), exact scalar SAC delivery duality $R_B=\frac{1}{2}\sup_\nu\min_\pi\underline{L}_\pi(\nu)$, and active gait-archive dispatch refuting feasibility in 37 groups (`179` bits, `14,550 < 14,553`).

## Directory Structure

```text
vol4/
├── README.md
├── paper/
│   ├── main.pdf                  # Compiled Volume IV monograph (0 warnings)
│   ├── main.tex, preamble.tex, macros.tex, refs.bib
│   ├── build.py, figures.py      # Reproducible PDF + vector figure generators
│   ├── figures/                  # 4 vector PDF figures
│   └── sections/                 # 9 modular LaTeX sections
└── lean/
    ├── REPRODUCE.md              # Offline Lean 4.34.0 + CLI reproduction guide
    ├── passive/                  # 10 modules / 70 decls (PhysicalID) + calibrate.py
    └── active/                   # 15 new modules / 79 new decls (ActiveID) + 4 reused + bounds.py + CLIs
```

## Quick Reproduction

```bash
# 1. Regenerate figures and compile PDF (requires pdflatex, bibtex, matplotlib, numpy)
#    Note: run figures.py explicitly before build.py whenever figures.py changes.
python paper/figures.py
python paper/build.py

# 2. Verify Lean 4.34.0 proofs offline (uses MATHLIB_PACKAGES; see lean/REPRODUCE.md)
cd lean/passive && python -B check_lean.py
cd ../active    && python -B check_lean.py

# 3. Run bundled CLI tools (calibrate.py requires numpy + scipy; active CLIs use stdlib only;
#    decide.py legitimately outputs 'undetermined' on the bundled example)
python -B lean/passive/calibrate.py lean/passive/examples/counts.json
python -B lean/active/control.py    lean/active/examples/shutter.json
python -B lean/active/decide.py     lean/active/examples/calibration.json
python -B lean/active/refresh.py    lean/active/examples/pulses.json
```

*(Full exact policy, 8-port apparatus, and integer gait scripts `integer_check.py`, `address.py`, `policy_check.py`, `integer_gait.py`, and `dispatch_check.py` reside in the companion archives `Physical-Identifiability-008.zip` and `Active-Observation-009.zip`; see [`lean/REPRODUCE.md`](lean/REPRODUCE.md).)*
