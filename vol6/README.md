# Volume VI: Near-Optimal JEPA Training, SIGReg Instability, and Reachability Barriers

> **Series:** *Limits of Platonic Alignment* (Vol. VI of X · Part I Finale & Epilogue)  
> **中文卷名：** 《柏拉图对齐的边界·卷六：近优 JEPA 训练、SIGReg 不稳定性与可达性障碍（上半场终卷）》  
> **Author:** Guicong Li (李桂聪)  
> **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf) (51 pp.)  
> **Formal Verification:** Selected results verified in Lean 4.34.0 + Mathlib `5ed29652` — **33 new modules, 253 new declarations** (+ 4 reused `Prior/` copies / 22 decls; `0 sorry`, `0` custom axioms)  
> **Series Navigation:** [Series Root](../README.md) · [← Volume V](../vol5/README.md) · [Interlude →](../INTERLUDE.md) · [Volume VII →](../vol7/README.md)

---

## Overview / 卷六导读

Volume VI concludes Part I of *Limits of Platonic Alignment* by separating **exact orthogonal-orbit uniqueness**, **near-optimal stability** (without predictor Lipschitz assumptions), and **optimizer reachability** across finite-frequency SIGReg, quantized human walking (Dana L. Lorenz & Antonie J. van den Bogert), single-frame copying obligations, and zero-decay AdamW continuation:

- **Loss-Based Value-Response Criterion (Sections 1–3):** Stability of fixed-rotation alignment (one $Q_i \in \mathrm{O}(m)$ per end, allowing reflections; proper $\mathrm{SO}(m)$ orientation conditions appear in Appendix C.2) across arbitrary architectures is equivalent to common two-sided derivatives of Gram-perturbed optimal values (`HasDerivAt`) plus a positive remaining scale; a single random quadratic probe detects nonuniqueness almost surely. Includes trainable last-layer elimination and sharp two-run error diameters.
- **Divergent Gradient Trajectories & SIGReg Instability (Sections 4–8):**
  - Open set of discrete gradient-descent trajectories for a 4-state ReLU head with vanishing excess and maximal sign error ($D\to 2$).
  - The grouped 8-state limits (Theorem 14) are indexed by two unit vectors, whereas in the independent 2-frame Gaussian model (Theorem 16) the limiting linear encoders admit reflections on arbitrary subspaces. **The exact zero-excess ($p = 0$) optimum already has a unique orthogonal orbit**, yet finite-frequency SIGReg keeps representations bounded while allowing near-optimal drift: in the **sampled two-frame arm with no copying ($p=0$)**, all `32/32` fits met the scale-normalized tolerance $H=(L-L_\star)/q\le 10^{-3}$ (note that dividing by $L_\star$ rather than $q$ multiplies excess by $\approx 10.43$, under which `0/32` pass); of their `496` unordered pairs, **`366`** (`12/16` disjoint pairs) keep fixed-map MSE $D_{12}\ge 0.5$ while state-conditioned maps drop below `0.01345`.
  - Quantized human-walking audit (`89.79°` worst principal angle at normalized excess $\eta/S_m=10^{-3}$ falling below `0.70°` with longer training, certified by rational Gershgorin gaps).
- **Single-Frame Obligations & Topological Loss Barriers (Section 10, `followup/`):**
  - Feeding $(z_1,z_1)$ on $p = 1\%$ of clips does not create exact orbit uniqueness (which already holds at $p = 0$), but **restores near-optimal stability** in the specified 3D linear-head 2-frame Gaussian model ($H_{0.01}\le 0.001 \Rightarrow D\le 4H_{0.01}\le 0.004$, and $D_{12}\le 0.016$ when both fits qualify), backed by directional integral lower bounds (`0.00156`, `0.00234`, `0.00123` under cap violation). With $1\%$ copying, `0/32` fits met the same normalized tolerance $H_{0.01}=(L_{0.01}-L_\star)/q\le 10^{-3}$; every continuous linear-head model path from any of these `32` endpoints to that sublevel crosses $H_{0.01}>0.02$ (discrete spectral-gap jump $>1/55$), and a fixed-encoder AM–GM Gaussian audit ($J_{\mathrm{G}}$, across 96 endpoints $\times$ 3 scoring probabilities = 288 evaluations) excludes all `32/32` $p=0.01$ endpoints ($H_{0.01}>0.0035885$) over *all* measurable predictors.
- **Series Epilogue, Remaining Learning Rate, and Open Problem (pp. 49–51):**
  - **A sufficient condition excluding reachability under the stated real-arithmetic zero-decay AdamW update** (Corollary 24 / eq. (46): $d_A(A_{t+n},\mathcal{P})\ge d_A(A_t,\mathcal{P})-21.9\sum_{i=0}^{n-1}\alpha_{t+i}$), certifying non-reachability whenever $\sum\alpha_{t+i}\le 0.05052$ (`25,260` steps at $2\times 10^{-6}$; conditioned explicitly on $H\le 0.001\Rightarrow D\le 4H$, $q$ interval, and initial distance).
  - Closes directly on the series' open problem ($p_\infty(s)>0$ vs. $p_\infty(s)=1$); the six-volume grand verification ledger (**154 new modules, 1,120 new declarations**) is recorded in Appendix D.7 (Table 15).

## Directory Structure

```text
vol6/
├── README.md
├── paper/
│   ├── main.pdf                  # Compiled Volume VI monograph + Series Epilogue (51 pp., 0 warnings)
│   ├── main.tex, preamble.tex, macros.tex, refs.bib, build.py
│   ├── figures/                  # 6 prebuilt vector PDF figures (corner, diameter, history, runs, sphere, transfer)
│   └── sections/                 # All harmonized Volume VI sections + Section 10 (masking) + Appendix D.7 ledger + Epilogue
└── lean/
    ├── REPRODUCE.md              # Offline Lean 4.34.0 rebuild & companion archive guide
    ├── proof/                    # 31 new modules / 226 decls + 4 reused Prior/ copies / 22 decls + proof/README.md
    ├── followup/                 # Masking.lean (14 decls) + Barrier.lean (13 decls)
    └── check_lean.py, lean-toolchain, lean-verification.txt, mask-verification.txt
```

## Quick Reproduction

```bash
# 1. Compile Volume VI PDF from bundled vector figures (requires pdflatex, bibtex; no figure script)
python paper/build.py

# 2. Rebuild all 33 new Lean 4.34.0 modules (+ 4 Prior/) offline (MATHLIB_PACKAGES; see lean/REPRODUCE.md)
cd lean
python -B check_lean.py
python -B check_lean.py --mask
```

*(Neural training scripts, saved `.pt` weights, and empirical CSV tables—such as `results/exact_history_summary.csv` for the 32-run baseline and `results/mask_models.csv`, `results/mask_bayes_models.csv`, `results/mask_inertia.csv`, `results/mask_uniform.csv` for the 96-endpoint masking sweep—are distributed in the companion Volume VI experiment bundle; see [`lean/REPRODUCE.md`](lean/REPRODUCE.md).)*
