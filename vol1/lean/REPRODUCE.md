# Reproducing Identical Cut Spectra, Different Tensor Subranks

The manuscript is [../paper/main.pdf](../paper/main.pdf). Start with
[Separation.lean](Separation.lean) for the exact three- and four-site results,
and [Splice.lean](Splice.lean) for the single-gate consequence.
The namespace is `Blind`.

## Check the proofs

Use Python 3.10 or later, Lean 4.34.0 and mathlib revision
`5ed2965256430c3649e86755f9576b54eca72435`.
The bundled package contains the earlier single-gate sources under `prior/`.
In the original collection they reside in the adjacent 001 project.

For an existing compiled mathlib installation set `ORGANIZATION_PACKAGES` to the
directory that contains the mathlib, batteries and other dependency checkouts,
each with its built `.lake/build/lib/lean` directory. Otherwise obtain the
pinned dependencies using Elan and Lake from this project directory.

```sh
lake update
lake exe cache get
python check.py
```

The Python check is the full entry point. It uses the machine's collection cache when
available, then the local Lake packages. It compiles the ten new modules with warnings
as errors and queries every named theorem and lemma for its dependencies. It checks
the earlier theorem `Rise.half_gap` separately. The expected final line is
`PASS: 93 local theorems/lemmas across 10 modules.`

A standalone run builds the 42 earlier modules needed by `OneInterval` before
the new modules. The collection run can reuse matching previous outputs.
`python check.py --rebuild-prior` forces a source build of these dependencies.
`python check.py --core` omits only `Splice.lean` and its dependency on 001.
The Lake library includes these same nine core modules. The conditional spectral
results quantify over a `Point` and the conditional gate results over a
`Rise.OneGate`. These are explicit parameters. There is no dependency on
a machine-checked construction of the two external spectral systems.

## Rebuild the paper

Run `python ../paper/build.py` with pdfLaTeX and BibTeX on PATH (produces the 13-page monograph
`../paper/main.pdf` with 0 warnings). The two vector figures are included. To regenerate them from
the order-four formulas run `python ../paper/figures.py` with ReportLab installed, then rebuild the
paper. The verification transcript in `verification.txt` was produced on the collection
installation, using source-matched compiled dependencies from `001`. Selected finite linear-algebra,
marginal, impossibility, and conditional-interface statements are verified here; external ATG/SAC
spectral constructions remain explicit parameters (`Point`, `Rise.OneGate`).
