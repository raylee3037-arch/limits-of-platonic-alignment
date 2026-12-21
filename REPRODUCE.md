# Reproducibility & Verification Guide (Volumes I–X)

*Limits of Platonic Alignment (Parts I & II, Volumes I–X)* — Guicong Li (李桂聪)

Reproducibility across all ten volumes is organized into **three separate tiers**: (1) instant local checks bundled directly in this repository, (2) full offline Lean 4.34.0 + Mathlib compilation, and (3) external raw physical/behavioral datasets, optional companion experiment archives, and LaTeX PDF rebuilds.

---

## Tier 1 — Instant Offline Verification (Bundled in This Repository)

1. **Precompiled Vector PDFs & Verbatim Axiom Logs (zero install):** Every volume ships with a vector monograph at `volN/paper/main.pdf` (**377 pages** total across Volumes I–X, zero LaTeX layout warnings) and verbatim Lean 4.34.0 `#print axioms` logs.
2. **Part I Lightweight Python Verifiers (Python 3.12+):** All 12 example commands across 11 bundled local scripts run without GPUs or raw downloads:
   - **Vol. II (`vol2/lean/`):** `exact/examples.py` (`numpy`), `approx/examples.py` (`numpy`, `scipy`), `approx/jepa.py` (`numpy`).
   - **Vol. III (`vol3/lean/`):** `reuse/sign_world.py` (`numpy`).
   - **Vol. IV (`vol4/lean/`):** `passive/calibrate.py passive/examples/counts.json` (`numpy`, `scipy`), `active/control.py active/examples/shutter.json` (stdlib), `active/decide.py active/examples/calibration.json` (stdlib; expected verdict: `undetermined`), `active/refresh.py active/examples/pulses.json` (stdlib).
   - **Vol. V (`vol5/lean/`):** `examples/compare.py examples/history.json`, `examples/compare.py examples/learned.json` (`numpy`), `examples/same_spectra.py` (`sympy`), `soft.py` (`numpy`, `sympy`).
   - **Vol. VI (`vol6/lean/`):** Lean 4 verification entry points (`check_lean.py`, `--mask`); neural checkpoints reside in the separate companion experiment bundle.
3. **Part II Complete Offline `verify.py` Harnesses & Interactive Controller (Python 3.12+/3.13+, `numpy`, plus `scipy` for Vol. X; run without `-O`):**
   ```powershell
   # Vol. VII: Lean inventory + frozen network audits + rational certificates + gait clock replay
   cd vol7 && python -B verify.py

   # Vol. VIII: link integrity + PDF/figure checks + Lean inventory + exact rational/symbolic checks
   cd ../vol8 && python -B verify.py

   # Vol. IX: rebuilds all 5 reference JSON tables (archive, temporal, prices, disclosure, critical)
   cd ../vol9 && python -B verify.py

   # Vol. X: rebuilds all 12 reference tables (geometry, population, 260 channels, 32 duals, 5480 DP budgets, 636 LPs, 8 MIPs, routing menus)
   cd ../vol10 && python -B verify.py

   # Vol. X interactive late-question & finite-budget tie-counter controller CLI
   python -B policy.py late 62 1 --word 3001
   python -B policy.py peak 2 1904 --past 3001
   python -B policy.py rates 1 1/2
   ```

---

## Tier 2 — Full Machine-Checked Lean 4.34.0 Compilation

- **Toolchain:** `leanprover/lean4:v4.34.0`
- **Mathlib commit:** `5ed2965256430c3649e86755f9576b54eca72435`
- **Axiom policy:** Every exported theorem and lemma is verified with `#print axioms` under `-DwarningAsError=true`; only `{propext, Classical.choice, Quot.sound}` are permitted (`0 sorry`, `0` custom axioms).
- **Environment variables:**
  - **Vols. I–III** (`vol1/lean`, `vol2/lean/{exact,approx}`, `vol3/lean/{tapping,reuse}`) read **`ORGANIZATION_PACKAGES`**.
  - **Vols. IV–X** (`vol4/lean/{passive,active}`, `vol5/lean`, `vol6/lean`, `vol7/`, `vol8/`, `vol9/`, `vol10/`) read **`MATHLIB_PACKAGES`**.
  - Both variables point to a read-only parent directory containing precompiled `mathlib` (`5ed29652`) and its dependencies (each with `.lake/build/lib/lean`). Only `vol1/lean`, `vol2/lean/{exact,approx}`, and `vol3/lean/tapping` bundle a `lakefile.toml`; for all other volumes, point `ORGANIZATION_PACKAGES` / `MATHLIB_PACKAGES` to an external precompiled Lake workspace rather than running `lake exe cache get` in place.

| Volume | PDF (`volN/paper/`) | Pages | Lean Env Var | Verification Entry Points & Logs | Verified Lean 4.34.0 Declarations |
| :--- | :--- | ---: | :--- | :--- | ---: |
| **Vol. I** | [`main.pdf`](vol1/paper/main.pdf) | 13 | `ORGANIZATION_PACKAGES` | [`vol1/lean/REPRODUCE.md`](vol1/lean/REPRODUCE.md): `check.py` · `verification.txt` | **10 mod / 93 decls** (+ 42 prior) |
| **Vol. II** | [`main.pdf`](vol2/paper/main.pdf) | 18 | `ORGANIZATION_PACKAGES` | [`vol2/lean/REPRODUCE.md`](vol2/lean/REPRODUCE.md): `{exact,approx}/check.py` | **60 mod / 399 decls** (+ 12 prior) |
| **Vol. III** | [`main.pdf`](vol3/paper/main.pdf) | 17 | `ORGANIZATION_PACKAGES` | [`vol3/lean/REPRODUCE.md`](vol3/lean/REPRODUCE.md): `{tapping,reuse}/check_lean.py` | **7 mod / 59 decls** |
| **Vol. IV** | [`main.pdf`](vol4/paper/main.pdf) | 29 | `MATHLIB_PACKAGES` | [`vol4/lean/REPRODUCE.md`](vol4/lean/REPRODUCE.md): `{passive,active}/check_lean.py` | **25 mod / 149 decls** (+ 4 prior) |
| **Vol. V** | [`main.pdf`](vol5/paper/main.pdf) | 26 | `MATHLIB_PACKAGES` | [`vol5/lean/REPRODUCE.md`](vol5/lean/REPRODUCE.md): `check_lean.py` & `supplement/check.py` | **19 mod / 167 decls** (+ 20 prior) |
| **Vol. VI** | [`main.pdf`](vol6/paper/main.pdf) | 51 | `MATHLIB_PACKAGES` | [`vol6/lean/REPRODUCE.md`](vol6/lean/REPRODUCE.md): `check_lean.py` & `--mask` | **33 mod / 253 decls** (+ 4 prior) |
| **Vol. VII** | [`main.pdf`](vol7/paper/main.pdf) | 84 | `MATHLIB_PACKAGES` | [`vol7/proof/README.md`](vol7/proof/README.md): `check_lean.py` · `lean-verification.txt` | **88 mod / 583 decls** (+ 26 prior) |
| **Vol. VIII** | [`main.pdf`](vol8/paper/main.pdf) | 73 | `MATHLIB_PACKAGES` | [`vol8/Lean.md`](vol8/Lean.md): `check_lean.py` · `lean-verification.txt` | **60 mod / 341 decls** (+ 6 prior) |
| **Vol. IX** | [`main.pdf`](vol9/paper/main.pdf) | 30 | `MATHLIB_PACKAGES` | [`vol9/Lean.md`](vol9/Lean.md): `check_lean.py` · `lean-verification.txt` | **22 mod / 134 decls** |
| **Vol. X** | [`main.pdf`](vol10/paper/main.pdf) | 36 | `MATHLIB_PACKAGES` | [`vol10/Lean.md`](vol10/Lean.md): `check_lean.py` · `lean-verification.txt` | **20 mod / 158 decls** (+ 2 prior) |
| **Total (I–X)** | All 10 built with `0` layout warnings | **377** | Lean 4.34.0 / Mathlib `5ed29652` | 460 `.lean` files total (`344` new + `116` prior copies) | **344 new mod / 2,336 new decls** |

---

## Tier 3 — External Datasets, Companion Archives & LaTeX Builds

### A. External Raw Physical & Behavioral Datasets
1. **SENS3 Tapping Dataset** (Vol. III; Balasubramanian, Kodak, & Vardar, 2024; CC BY-NC 4.0): <https://arxiv.org/abs/2401.01818> · <https://doi.org/10.4121/e7f8f6dd-b61c-42fc-bea9-5ff103cbe396.v1>.
2. **Perturbed Human Walking Dataset** (Vols. III, IV, VI, VII; Dana L. Lorenz & Antonie J. van den Bogert, 2024; CC BY 4.0): *PeerJ* 12:e17256, <https://doi.org/10.7717/peerj.17256> · Zenodo `RawData.zip` <https://zenodo.org/records/10557913>. A CC-BY-4.0 derived event-window subset is bundled in [`vol7/data/gait.npz`](vol7/data/README.md).
3. **Human Perceptual Similarity Benchmarks** (Vol. VIII; TPIPS, Tarhan–Konkle, Jiang): raw third-party annotation files are **not** redistributed; see [`vol8/REPRODUCE.md`](vol8/REPRODUCE.md) for official upstream URLs and local re-analysis scripts.

### B. Part I Heavy Companion Experiment Archives
Heavy derived empirical tables, full integer certificate suites, and saved PyTorch checkpoints for Volumes III–VI (SENS3 & perturbed-gait derived tables, 238 strict PD certificates, 8-port active-policy tables, Vol. V enumerations, and Vol. VI's 96-endpoint masking checkpoints) are maintained separately from this lightweight monograph repository.

### C. Rebuilding the Monographs from LaTeX Sources
All ten monographs compile cleanly with `pdflatex` (and `bibtex` for Vols. I–VI) under TeX Live / TinyTeX 2025–2026 (`newtxtext`, `newtxmath`, `inconsolata`, `microtype`, `booktabs`, `fancyhdr`, `titlesec`, `enumitem`, `hyperref`, `amsmath`/`amsthm`/`mathtools`, plus `tikz` for Vols. VII–X):
- **Vols. I–VI:** run `python -B paper/build.py` inside `volN/` (regenerate figures explicitly via `paper/figures*.py` if modified; requires `reportlab` for Vols. I–II and `matplotlib`/`numpy` for Vols. III–V).
- **Vols. VII–X:** run `python -B paper/build.py` inside `volN/` (writes directly to `volN/paper/main.pdf`).
