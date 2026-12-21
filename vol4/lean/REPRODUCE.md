# Reproducing Volume IV Lean 4 Proofs, Bundled CLIs, and Companion Audits

Volume IV ships two standalone, offline-reproducible Lean 4.34.0 bundles built against Mathlib
commit `5ed2965256430c3649e86755f9576b54eca72435` (no network downloads, no `sorry`, no custom
axioms). Selected finite-state identifiability, control, duality, and Chebyshev bounds are
formalized here; analytic continuous-space and empirical-gait arguments are documented in
`../paper/main.pdf` (Section 9) and checked via the companion archives below.

| Bundle | Namespace | Modules | Declarations | Audit Log |
|---|---|---:|---:|---|
| `passive/` (Part I, source `008`) | `PhysicalID` | 10 | 70 | [`passive/lean-verification.txt`](passive/lean-verification.txt) |
| `active/` (Part II, source `009`) | `ActiveID` (+ 4 reused `PhysicalID`) | 15 new (+ 4 reused) | 79 new (+ 23 reused) | [`active/lean-verification.txt`](active/lean-verification.txt) |
| **Volume IV Distinct Total** | — | **25 new** | **149 new** | `0 sorry`, `0` custom axioms |

## 1. Lean 4.34.0 Rebuild

Neither `passive/` nor `active/` ships a `lakefile.toml`; do **not** run `lake exe cache get` inside
these subdirectories. Instead, prepare an external Lean 4.34.0 + Mathlib `5ed29652` Lake workspace
and point `MATHLIB_PACKAGES` to its precompiled packages parent directory (containing `mathlib` and
its dependencies, each with `.lake/build/lib/lean`), then run:

```bash
# Part I — Passive Identifiability (10 modules, 70 declarations)
cd passive
python -B check_lean.py

# Part II — Active Observation & Intervention (19 modules total: 15 new + 4 reused)
cd ../active
python -B check_lean.py
```

Both scripts sort modules topologically by local `import`, compile each file with
`lean -j2 -DwarningAsError=true`, forbid `sorry`/`axiom`/`admit`/`native_decide`/`unsafe`, and
verify `#print axioms` against `{propext, Classical.choice, Quot.sound}`.

## 2. Bundled CLI Tools

- `passive/calibrate.py` requires **`numpy`** and **`scipy`**.
- `active/control.py`, `active/decide.py`, and `active/refresh.py` use the **Python standard
  library** only (`active/bounds.py` is bundled alongside `active/refresh.py`).
- On `active/examples/calibration.json`, `active/decide.py` legitimately outputs **`undetermined`**
  (illustrating the unresolved-pair case when the observed match-rate interval straddles the
  copositivity threshold).

```bash
# Passive interval calibration certificate (008; requires numpy + scipy)
python -B passive/calibrate.py passive/examples/counts.json

# Stateful zero-error shutter planner (009; stdlib)
python -B active/control.py active/examples/shutter.json

# Paired match-rate copositivity certifier (009; stdlib; expected status: undetermined)
python -B active/decide.py active/examples/calibration.json

# Imperfect-reset Chebyshev pulse depth & trial calculator (009; stdlib, uses bundled bounds.py)
python -B active/refresh.py active/examples/pulses.json
```

## 3. Companion Experiment Archives & Raw Gait Data

Full exact-integer gait checks and active-policy verifiers reside in the companion release archives
(not duplicated inside this repository):

- **`Physical-Identifiability-008.zip`**: `integer_check.py` (verifies the 20-cell gait temporal-link
  consistency and exact passive integer bounds on derived gait tables).
- **`Active-Observation-009.zip`**: `address.py` and `results/active_choice.csv` (8-port apparatus
  table), `policy_check.py` (exact 4-world policy certificate), and `integer_gait.py` /
  `dispatch_check.py` (exact integer gait active replay and 179-bit dispatch refutation
  `14,550 < 14,553`).
- **External raw gait dataset** (Dana L. Lorenz & Antonie J. van den Bogert, *PeerJ* 12, e17256,
  2024, <https://doi.org/10.7717/peerj.17256>): fixed Zenodo archive at
  <https://zenodo.org/records/10557913> (`doi:10.5281/zenodo.10557913`, CC BY 4.0).

## 4. Paper & Vector Figures

Regenerating Volume IV figures requires `matplotlib` and `numpy`. Because `../paper/build.py` checks
only whether figure PDFs already exist, run `python ../paper/figures.py` explicitly whenever
`figures.py` is modified, then run `python ../paper/build.py` (`29 pp.`, `0 warnings`).
