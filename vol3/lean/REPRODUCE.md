# Reproducing Volume III Lean 4 Audits, Certificates, and Data Pipelines

Volume III separates reproducibility into three explicit tiers: bundled local checks, companion
experiment archives, and external raw physical datasets.

## Tier 1 — Bundled Local Lean 4 Audits & Symbolic Checks (In This Repository)

Volume III ships two SHA-256-verified Lean 4.34.0 bundles pinned to Mathlib revision
`5ed2965256430c3649e86755f9576b54eca72435` (compiled with `-DwarningAsError=true`, standard axioms
`propext`, `Classical.choice`, `Quot.sound` only; **7 new modules, 59 new declarations**):

1. **`tapping/`** (from `005a`): **1** module (`PhaseBound.lean`) / **9** declarations covering the
   general template-variance two-sided bounds and rational SENS3 thresholds. Ships `lakefile.toml`
   and audit log [`tapping/verification.txt`](tapping/verification.txt).
2. **`reuse/`** (from `007`, namespace `StableViews`): **6** modules under `proof/`
   (`Compatible.lean`, `Reuse.lean`, `Overlap.lean`, `Bounds.lean`, `Obstruction.lean`,
   `Detection.lean`) / **50** declarations, plus `sign_world.py` (verifies the constructed 3-env and
   4-env binary sign worlds via exact enumeration of 256 and 512 states). Audit log:
   [`reuse/lean-verification.txt`](reuse/lean-verification.txt).

**Lean workspace setup:** Both `tapping/check_lean.py` and `reuse/check_lean.py` read
`ORGANIZATION_PACKAGES`, pointing to a directory of precompiled Mathlib `5ed29652` and dependency
checkouts (each with `.lake/build/lib/lean`). Because `reuse/` does not bundle a `lakefile.toml`,
do not run `lake exe cache get` inside `reuse/`; instead prepare an external Lean 4.34.0 + Mathlib
`5ed29652` Lake workspace (or use `tapping/`'s `lakefile.toml` via `lake update && lake exe cache get`)
and point `ORGANIZATION_PACKAGES` at its `.lake/packages` directory.

```powershell
# Tapping template-variance bundle (9 declarations)
Set-Location tapping
python -B check_lean.py

# Cross-environment reuse bundle (50 declarations) + constructed sign-world check (requires numpy)
Set-Location ../reuse
python -B check_lean.py
python -B sign_world.py
```

Regenerating Volume III vector figures (`../paper/figures.py`) requires `matplotlib` and `numpy`.

## Tier 2 — Companion Release Archives (Derived Feature Tables & Integer Certificates)

Full empirical covariance tables, 128 SENS3 integer congruence certificates, gait integer bounds,
and the 238 strict integer positive-definite certificates / $1{,}048{,}575$-subset 20-cell gait
enumeration are distributed via the companion release archives:

- **`SENS3-Alignment-005a.zip`**: derived 8,000-window / 1,440-row SENS3 feature tables and the 128
  integer congruence checks. *(Does **not** contain raw SENS3 video/audio/acceleration files.)*
- **`Gait-Alignment-006.zip`**: derived 2,009-step perturbed-gait feature tables (`T0`–`T4`),
  post-rhythm controls, and integer-certified bounds. *(Does **not** contain `RawData.zip`.)*
- **`Stable-Readouts-007.zip`**: cross-environment reuse verifiers, 238 strict integer PD
  certificates, the 4/40 transfer decomposition (`4 + (18 + 2 + 16)`), and the exhaustive
  $1{,}048{,}575$-subset 20-cell conflict classification.

## Tier 3 — External Raw Physical Datasets (Separate Downloads)

To rebuild derived feature windows from raw sensor recordings, download the original public
datasets directly from their archival hosts (preserving original authors, versions, and licenses):

1. **SENS3 Tapping Dataset** (Balasubramanian, Kodak, & Vardar, 2024; CC BY-NC 4.0):
   - Paper: <https://arxiv.org/abs/2401.01818> (*SENS3: Multisensory Database of Finger-Surface Interactions and Corresponding Sensations*)
   - Data record: <https://doi.org/10.4121/e7f8f6dd-b61c-42fc-bea9-5ff103cbe396.v1> (4TU.ResearchData)
2. **Perturbed Human Walking Dataset** (Dana L. Lorenz & Antonie J. van den Bogert, 2024; CC BY 4.0):
   - Journal paper: *PeerJ* 12, e17256, <https://doi.org/10.7717/peerj.17256> (*A Comprehensive Dataset on Biomechanics and Motor Control During Human Walking with Discrete Mechanical Perturbations*)
   - Fixed dataset archive (`RawData.zip`): <https://zenodo.org/records/10557913> (`doi:10.5281/zenodo.10557913`)
