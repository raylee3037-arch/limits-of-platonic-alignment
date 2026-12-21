# Reproducing Volume II Lean 4 Audits and Numerical Checks

Volume II contains two standalone, SHA-256-verified Lean 4.34.0 bundles pinned to Mathlib revision
`5ed2965256430c3649e86755f9576b54eca72435` (compiled with `-DwarningAsError=true`, standard axioms
`propext`, `Classical.choice`, `Quot.sound` only):

1. **`exact/`** (from `003`, namespace `Align`): **26** new modules / **149** new declarations
   (+ 8 reused `Prior/` copies / 79 declarations). Entry points: `Alignment.lean`, `ContextSharp.lean`.
2. **`approx/`** (from `004`, namespace `Approx`): **34** new modules / **250** new declarations
   (+ 4 reused `Prior/` copies / 33 declarations). Entry points: `Criterion.lean`, `LawGap.lean`, `LocalOptima.lean`.

*(Verification scope: analytic extensions such as Example 4.5's 8-state identical-$\overline{P}$
counterexample, Proposition 6.3, and the continuous circle analysis are proved analytically in
`../paper/main.pdf` and are not part of the 399-declaration Lean inventory.)*

## Commands & Dependencies

Both `exact/` and `approx/` ship a `lakefile.toml`. Set `ORGANIZATION_PACKAGES` to a precompiled
Mathlib packages directory if available (or run `lake update` and `lake exe cache get` inside each
subdirectory). Python scripts require `numpy`, plus `scipy` for `approx/examples.py`; regenerating
the paper figures via `../paper/figures_exact.py` and `../paper/figures_approx.py` requires `reportlab`.

```powershell
# Part I: Exact alignment bundle (126 vs. 0 total MSE at m = 126)
Set-Location exact
python -B check.py
python -B examples.py

# Part II: Approximate alignment & spectral JEPA bundle
# approx/examples.py checks full matrix spectra at N = 5, 7 and algebraic/witness checks up to N = 52
# (the n = 729 table entry is the 3 x n grid formula). approx/jepa.py reproduces 6/11 vs. 50/33 at n = 9.
Set-Location ../approx
python -B check.py
python -B examples.py
python -B jepa.py
```

Verbatim audit logs are archived at `exact/verification.txt` and `approx/verification.txt`.
