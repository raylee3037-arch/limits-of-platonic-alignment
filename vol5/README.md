# Volume V: Dynamic Partial-Observation JEPAs and the Learned-Predictor Cliff

> **Series:** *Limits of Platonic Alignment: Multi-Site Blindness, Physical Identifiability, and JEPA Training Dynamics* (Vol. V of VI)  
> **中文卷名：** 《柏拉图对齐的边界·卷五：动态部分观测 JEPA 与可学习预测器稳定崖》  
> **Author:** Guicong Li (李贵聪)  
> **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf) (26 pp.)  
> **Formal Verification:** Selected results verified in Lean 4.34.0 + Mathlib `5ed29652` — **19 new modules, 167 new declarations** (+ 20 reused `Prior/` copies / 131 decls; `0 sorry`, `0` custom axioms)  
> **Series Navigation:** [Series Root](../README.md) · [← Volume IV](../vol4/README.md) · [Volume VI →](../vol6/README.md)

---

## Overview / 卷五导读

Volume V characterizes population optima and near-optima of dynamic partial-observation Joint-Embedding Predictive Architectures (JEPAs) with heterogeneous positive-pair laws under one fixed orthogonal matrix $Q_i \in \mathrm{O}(m)$ per end (allowing reflections; fixed across time and environments for a chosen tuple of fits). Selected finite-state exact, pruning, and same-spectrum results are verified in Lean 4.34.0 (**19 new modules, 167 new declarations**); analytic arguments including Bures–Wasserstein variational duality, sliced Fantope extremality, depth-$d$ critical exponents, and nonconvex soft-covariance duality are proved analytically in `paper/main.pdf` (explicitly itemized in Section 10):

- **Exact & Approximate Identity-Predictor Criteria (Sections 1–5):**
  - Visible cutoff vanishing ($E_i=0$ at every split cutoff) + native-scale labelled Gram equality as exact iff conditions across time and environments.
  - Bures–Wasserstein variational support duality ($h_i(I-Z)+h_j(I-Z^{-1})\le m\varepsilon$) for all pairs of optima and $\eta$-near-minimizers (sliced Fantope extremality), rank-$m$ simultaneous Gram factorization across groups, and the phase-history separation curve $\mathcal{D}(\eta,\rho)$.
- **Learned-Predictor Cliff & Sharp Lipschitz Scaling (Sections 6–7):**
  - Monotone linear pruning sequence $U_0 \supset U_1 \supset \cdots \supset U_d$ deciding exact attainment and exact minimizer closure, contrasted with the exact-vs-near-optimal cliff: for each fixed positive slack $\eta>0$, $\overline{\mathcal{A}_\eta}$ equals the oracle $\eta$-sublevel set, and taking the intersection $\bigcap_{\eta>0}\overline{\mathcal{A}_\eta}$ recovers the entire *unpruned* oracle optimum set.
  - Under an $L$-Lipschitz predictor bound, distance to the closure of unconstrained optimal frames is controlled at rate $C(1+L)^d\sqrt{\eta}$ (lifting to cross-site alignment under exact all-optima agreement and deployment coverage), and explicit depth-$d$ Markov chains show that $\eta_n L_n^{2d}\to 0$ is sharp across the class of fixed finite depth-$\le d$ problems (with instance-dependent constants).
- **Same-Spectrum Blindness & Soft-Covariance Penalties (Sections 8–9):**
  - Minimal 4-state Householder counterexample (`supplement/OrbitRange.lean`, 29 decls): under the common whitening law $p=\nu=\mathrm{Unif}(4)$, both operators' spectra $(1,2c,c,0)$, spectral gap $c$, and difference singular values $(c,c,0,0)$ stay completely frozen while alignment error sweeps $[0,2]$ continuously (with 3-state rigidity holding under $p=\nu$, whereas evaluating under a shared skewed deployment law $p=(1/2,1/4,1/4)\neq\nu$ already splits three-state same-spectrum error into `0.444330` vs. `0.623690`).
  - General rotation-invariant gap criterion $M_\varepsilon(\delta)>0$, closed-form soft-covariance optima exposing shrinkage mismatch ($D_p = 1 - \sqrt{3}/2$), and exact nonconvex rank-$m$ support-function duality.

## Directory Structure

```text
vol5/
├── README.md
├── paper/
│   ├── main.pdf                  # Compiled Volume V monograph (0 warnings)
│   ├── main.tex, preamble.tex, macros.tex, refs.bib
│   ├── build.py, figures.py      # Reproducible PDF + supplement figure script
│   ├── figures/                  # phase-figure.pdf, depth-figure.pdf, fig_supplements.pdf
│   └── sections/                 # 10 modular LaTeX sections
└── lean/
    ├── REPRODUCE.md              # Offline Lean 4.34.0 + calculator guide
    ├── proof/                    # 18 new modules / 138 decls + 20 Prior/ modules / 131 decls
    ├── supplement/               # OrbitRange.lean (29 decls) + check.py
    ├── check_lean.py, lean-toolchain, lean-verification.txt
    ├── soft.py                   # Soft-covariance primal-dual verifier
    └── examples/                 # compare.py, finite.py, same_spectra.py, JSON fixtures
```

## Quick Reproduction

```bash
# 1. Regenerate supplement figure and compile PDF (requires matplotlib, numpy, pdflatex, bibtex)
#    Note: run figures.py explicitly before build.py whenever figures.py changes.
python paper/figures.py
python paper/build.py

# 2. Rebuild main 18 new Lean modules (+ 20 Prior/) and 29-decl supplement offline (MATHLIB_PACKAGES)
cd lean
python -B check_lean.py
python -B supplement/check.py

# 3. Run symbolic/numerical cross-checks (same_spectra.py requires sympy; soft.py requires numpy + sympy; compare.py uses bundled finite.py)
python -B examples/compare.py examples/history.json
python -B examples/compare.py examples/learned.json
python -B examples/same_spectra.py
python -B soft.py
```

*(Full enumeration scripts and raw companion logs reside in `Fixed-Rotation-JEPA-010.zip`; see [`lean/REPRODUCE.md`](lean/REPRODUCE.md).)*
