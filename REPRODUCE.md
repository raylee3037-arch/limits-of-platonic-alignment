# Reproducibility & Verification Guide

*Limits of Platonic Alignment (Volumes I–VI)* — Guicong Li

Reproducibility across Volumes I–VI is organized into **three separate tiers**: (1) instant local
checks bundled directly in this repository, (2) full offline Lean 4.34.0 compilation, and
(3) external raw physical datasets alongside companion release archives containing derived tables,
integer certificates, and saved PyTorch weights.

---

## Tier 1 — Instant Local Checks (Bundled in This Repository)

1. **Precompiled PDFs & Verbatim Axiom Logs (zero install):** Every volume ships with a vector PDF
   at `volN/paper/main.pdf` (`154 pp.` total, `0` LaTeX/BibTeX warnings) and verbatim Lean 4.34.0
   axiom logs (`verification.txt`, `lean-verification.txt`, and `mask-verification.txt` as listed
   below).
2. **Bundled Lightweight Python Verifiers (Python 3.12+):** All 12 example commands across 11
   distinct local scripts below run directly from this repository without GPUs or raw gigabyte
   downloads:
   - **Vol. II (`vol2/lean/`):**
     - `exact/examples.py` (`numpy`): reproduces `126 vs. 0` total squared error on $(T,V)$ at $m = 126$.
     - `approx/examples.py` (`numpy`, **`scipy`**): checks full matrix spectra at $N = 5, 7$ and algebraic/witness bounds up to $N = 52$ ($n = 729$ is the $3 \times n$ grid formula).
     - `approx/jepa.py` (`numpy`): reproduces `6/11` vs. `50/33` on the $n = 9$ shared JEPA task.
   - **Vol. III (`vol3/lean/`):**
     - `reuse/sign_world.py` (**`numpy`**): verifies the constructed 3-env (`7/9`) and 4-env (`5/6`) nonlinear sign worlds.
   - **Vol. IV (`vol4/lean/`):**
     - `passive/calibrate.py passive/examples/counts.json` (`numpy`, **`scipy`**): passive interval calibration certificate.
     - `active/control.py active/examples/shutter.json` (stdlib): stateful zero-error shutter planner.
     - `active/decide.py active/examples/calibration.json` (stdlib): paired match-rate copositivity certifier (**expected output:** `undetermined`, which is a valid verdict when the interval straddles the threshold).
     - `active/refresh.py active/examples/pulses.json` (stdlib; uses bundled `active/bounds.py`): imperfect-reset Chebyshev pulse calculator (`varying_min_depth: 2`, `fixed_min_depth: 4`, `31,578` pairs).
   - **Vol. V (`vol5/lean/`):**
     - `examples/compare.py examples/history.json` & `examples/compare.py examples/learned.json` (`numpy`; uses bundled `examples/finite.py`).
     - `examples/same_spectra.py` (**`sympy`**): verifies the 4-state same-spectrum family.
     - `soft.py` (**`numpy`**, **`sympy`**): verifies 65 soft-covariance primal-dual instances (`max_gap < 1.50e-7`).
   - **Vol. VI (`vol6/lean/`):** contains Lean 4 verification entry points only; neural weight audits and empirical CSV checks live in `Stable-JEPA-011.zip` (Tier 3).

---

## Tier 2 — Full Machine-Checked Lean 4.34.0 Compilation

- **Toolchain:** `leanprover/lean4:v4.34.0`
- **Mathlib commit:** `5ed2965256430c3649e86755f9576b54eca72435`
- **Axiom policy:** Every exported theorem and lemma is verified with `#print axioms` under `-DwarningAsError=true`; only `{propext, Classical.choice, Quot.sound}` are permitted (`0 sorry`, `0` custom axioms).
- **Environment variables & Lake workspaces:**
  - **Vols. I–III** (`vol1/lean`, `vol2/lean/{exact,approx}`, `vol3/lean/{tapping,reuse}`) read **`ORGANIZATION_PACKAGES`**.
  - **Vols. IV–VI** (`vol4/lean/{passive,active}`, `vol5/lean` including `supplement/check.py`, `vol6/lean`) read **`MATHLIB_PACKAGES`**.
  - Both variables point to a parent directory containing precompiled `mathlib` (`5ed29652`) and its dependencies (each with `.lake/build/lib/lean`).
  - Only `vol1/lean`, `vol2/lean/exact`, `vol2/lean/approx`, and `vol3/lean/tapping` bundle a `lakefile.toml` (where `lake update && lake exe cache get` can be run locally). Subdirectories **without** a `lakefile.toml` (`vol3/lean/reuse`, `vol4/lean/{passive,active}`, `vol5/lean`, `vol6/lean`) must **not** be initialized by running `lake exe cache get` in place; instead prepare an external Lean 4.34.0 + Mathlib `5ed29652` Lake workspace and point `ORGANIZATION_PACKAGES` / `MATHLIB_PACKAGES` at its `.lake/packages` directory.

| Volume | PDF (`volN/paper/`) | Pages | Lean Env Var | Verification Entry Points & Logs (`volN/lean/`) | New Lean Declarations (+ Reused) |
| :--- | :--- | ---: | :--- | :--- | ---: |
| **Vol. I** | [`main.pdf`](vol1/paper/main.pdf) | 13 | `ORGANIZATION_PACKAGES` | [`REPRODUCE.md`](vol1/lean/REPRODUCE.md): `check.py` (or `--core`) · `verification.txt` | 10 mod / 93 decls (+ 42 reused) |
| **Vol. II** | [`main.pdf`](vol2/paper/main.pdf) | 18 | `ORGANIZATION_PACKAGES` | [`REPRODUCE.md`](vol2/lean/REPRODUCE.md): `{exact,approx}/check.py` · `{exact,approx}/verification.txt` | 60 mod / 399 decls (+ 12 reused) |
| **Vol. III** | [`main.pdf`](vol3/paper/main.pdf) | 17 | `ORGANIZATION_PACKAGES` | [`REPRODUCE.md`](vol3/lean/REPRODUCE.md): `{tapping,reuse}/check_lean.py` · `tapping/verification.txt`, `reuse/lean-verification.txt` | 7 mod / 59 decls (+ 0 reused) |
| **Vol. IV** | [`main.pdf`](vol4/paper/main.pdf) | 29 | `MATHLIB_PACKAGES` | [`REPRODUCE.md`](vol4/lean/REPRODUCE.md): `{passive,active}/check_lean.py` · `{passive,active}/lean-verification.txt` | 25 mod / 149 decls (+ 4 reused) |
| **Vol. V** | [`main.pdf`](vol5/paper/main.pdf) | 26 | `MATHLIB_PACKAGES` | [`REPRODUCE.md`](vol5/lean/REPRODUCE.md): `check_lean.py` & `supplement/check.py` · `lean-verification.txt`, `supplement/verification.txt` | 19 mod / 167 decls (+ 20 reused) |
| **Vol. VI** | [`main.pdf`](vol6/paper/main.pdf) | 51 | `MATHLIB_PACKAGES` | [`REPRODUCE.md`](vol6/lean/REPRODUCE.md): `check_lean.py` & `--mask` · `lean-verification.txt`, `mask-verification.txt` | 33 mod / 253 decls (+ 4 reused) |
| **Total (I–VI)** | All 6 compiled with `0` warnings | **154** | Lean 4.34.0 / Mathlib `5ed29652` | 236 `.lean` files total (`154` new + `82` reused copies) | **154 mod / 1,120 new decls** |

---

## Tier 3 — External Raw Datasets & Companion Experiment Archives

Raw physical sensor recordings, derived empirical tables, integer certificates, and saved PyTorch
checkpoints are distributed separately from this lightweight monograph repository:

### A. External Raw Physical Datasets (Public Archival Hosts)
1. **SENS3 Tapping Dataset** (Balasubramanian, Kodak, & Vardar, 2024; CC BY-NC 4.0):
   - Paper: <https://arxiv.org/abs/2401.01818> (*SENS3: Multisensory Database of Finger-Surface Interactions and Corresponding Sensations*)
   - Data record: <https://doi.org/10.4121/e7f8f6dd-b61c-42fc-bea9-5ff103cbe396.v1> (4TU.ResearchData)
2. **Perturbed Human Walking Dataset** (Dana L. Lorenz & Antonie J. van den Bogert, 2024; CC BY 4.0):
   - Paper: *PeerJ* 12, e17256, <https://doi.org/10.7717/peerj.17256> (*A Comprehensive Dataset on Biomechanics and Motor Control During Human Walking with Discrete Mechanical Perturbations*)
   - Fixed Zenodo archive (`RawData.zip`): <https://zenodo.org/records/10557913> (`doi:10.5281/zenodo.10557913`)

### B. Companion Experiment Archives (Release Attachments: Derived Tables, Certificates, & Neural Weights)
*(These seven versioned ZIP archives are maintained separately from this lightweight monograph repository and are distributed as companion release assets / archival bundles; raw external datasets are linked permanently in Part A above.)*
- **`SENS3-Alignment-005a.zip`** (Vol. III): derived SENS3 feature windows and 128 integer congruence checks *(does not include raw video/audio)*.
- **`Gait-Alignment-006.zip`** (Vol. III): derived 2,009-step gait feature tables (`T0`–`T4`) and integer bounds *(does not include `RawData.zip`)*.
- **`Stable-Readouts-007.zip`** (Vol. III): 238 strict integer PD certificates, 4/40 transfer audit, and exhaustive $1{,}048{,}575$-subset 20-cell gait classification.
- **`Physical-Identifiability-008.zip`** (Vol. IV): `integer_check.py` for 20-cell gait temporal-link consistency and exact passive integer bounds.
- **`Active-Observation-009.zip`** (Vol. IV): `address.py` and `results/active_choice.csv` for the 8-port apparatus, `policy_check.py` for the 4-world policy certificate, and `integer_gait.py` / `dispatch_check.py` for the 179-bit gait active replay.
- **`Fixed-Rotation-JEPA-010.zip`** (Vol. V): full population enumerations and extended diagnostics from source `010`.
- **`Stable-JEPA-011.zip`** (Vol. VI): PyTorch training scripts, saved checkpoints, and empirical CSV tables—including `results/exact_history_models.csv` / `exact_history_pairs.csv` / `exact_history_summary.csv` (32-run baseline & `366/496` pairs), `results/mask_models.csv` / `mask_summary.csv` / `mask_inertia.csv` / `mask_uniform.csv` / `mask_caps.csv` (96-endpoint masking sweep & 512-cell Riemann lower sums), and `results/mask_bayes_models.csv` / `mask_bayes.csv` generated by `experiments/mask_bayes.py` (96 endpoints $\times$ 3 scoring probabilities = 288 evaluations).

---

## LaTeX & Vector Figure Build Environment

All six monographs compile with standard `pdflatex` + `bibtex` (tested on TinyTeX / TeX Live
2025–2026) using `newtxtext`, `newtxmath`, `inconsolata`, `microtype`, `booktabs`, `fancyhdr`,
`titlesec`, `enumitem`, `hyperref`, and `amsmath`/`amsthm`/`mathtools`.

- **Vols. I–II (`vol1/paper/figures.py`, `vol2/paper/figures_exact.py`, `vol2/paper/figures_approx.py`):** regenerate vector figures with **`reportlab`**.
- **Vols. III–V (`vol3/paper/figures.py`, `vol4/paper/figures.py`, `vol5/paper/figures.py`):** regenerate vector figures with **`matplotlib`** and **`numpy`**. Because `vol4/paper/build.py` and `vol5/paper/build.py` check only whether figure PDFs exist on disk, run `python paper/figures.py` explicitly before `python paper/build.py` whenever a figure script is modified.
- **Vol. VI (`vol6/paper/`):** ships prebuilt vector PDFs under `paper/figures/` (no figure-generation script); run `python paper/build.py` directly.
