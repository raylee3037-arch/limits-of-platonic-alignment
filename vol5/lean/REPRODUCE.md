# Reproducing Volume V Lean 4 Proofs, Symbolic Checks, and Companion Archive

Volume V bundles **19 new Lean 4.34.0 modules (167 new theorem and lemma declarations)** under
namespace `Platonic` alongside **20 reused dependency-closure copies (131 declarations)** from
Volume II under `proof/Prior/`, all built against Mathlib commit
`5ed2965256430c3649e86755f9576b54eca72435` with `-DwarningAsError=true` (`0 sorry`, `0` custom
axioms). Analytic bridges (Bures–Wasserstein variational form, sliced Fantope extremality, depth-$d$
critical exponents, and soft-covariance primal-dual theorems) are proved in `../paper/main.pdf` and
itemized in Section 10.

| Component | Path | Modules | Declarations | Audit Log |
|---|---|---:|---:|---|
| Main dynamic JEPA proofs | `proof/*.lean` | 18 new | 138 new | [`lean-verification.txt`](lean-verification.txt) |
| Same-spectrum 4-state appendix | `supplement/OrbitRange.lean` | 1 new | 29 new | [`supplement/verification.txt`](supplement/verification.txt) |
| Reused dependency closure (Vol. II) | `proof/Prior/*.lean` | 20 prior | 131 prior | Included in `lean-verification.txt` |
| **Volume V New Total** | — | **19 new** | **167 new** | `0 sorry`, `0` custom axioms |

## 1. Offline Lean 4.34.0 Rebuild

`vol5/lean/` does not ship a `lakefile.toml`; do **not** run `lake exe cache get` here. Prepare an
external Lean 4.34.0 + Mathlib `5ed29652` Lake workspace and set `MATHLIB_PACKAGES` to its
precompiled packages parent directory (containing `mathlib` and its dependencies with built
`.lake/build/lib/lean`), then run from `vol5/lean/`:

```bash
# Main 18 new modules + 20 Prior/ closure (reads MATHLIB_PACKAGES)
python -B check_lean.py

# 29-declaration 4-state same-spectrum & 3-state rigidity appendix (inherits MATHLIB_PACKAGES via check_lean)
python -B supplement/check.py
```

## 2. Bundled Symbolic & Numerical Cross-Checks

`examples/finite.py` is bundled alongside `examples/compare.py`. Dependencies: `numpy` (for
`compare.py`), `sympy` (for `same_spectra.py`), and both **`numpy` and `sympy`** (for `soft.py`).

```bash
# Exact population comparison CLI on included JSON fixtures (uses bundled examples/finite.py)
python -B examples/compare.py examples/history.json
python -B examples/compare.py examples/learned.json

# SymPy verification of the 4-state same-spectrum family (requires sympy)
python -B examples/same_spectra.py

# Soft-covariance nonconvex rank-m support duality audit (65 instances; max gap < 1.50e-7)
python -B soft.py
```

## 3. Paper Figures & Companion Archive

- **Paper & Figures:** Regenerating `../paper/figures/fig_supplements.pdf` via `../paper/figures.py`
  requires `matplotlib` and `numpy`. Because `../paper/build.py` skips figure generation when the
  output PDF already exists, run `python ../paper/figures.py` explicitly after modifying
  `figures.py`, then run `python ../paper/build.py` (`26 pp.`, `0 warnings`).
- **Companion Archive (`Fixed-Rotation-JEPA-010.zip`):** Full enumeration runs and extended
  diagnostic artifacts from source `010` are distributed separately in `Fixed-Rotation-JEPA-010.zip`.
