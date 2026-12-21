# Volume VII: What Must the Controller Keep?

> **Series:** *Limits of Platonic Alignment* (Vol. VII of X · Part II Opening)  
> **中文卷名：** 《柏拉图对齐的边界·卷七：控制器必须留下什么？主动观测与固定对齐的悬置代价》  
> **Author:** Guicong Li (李桂聪)  
> **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf) (84 pp.)  
> **Formal Verification:** Selected results verified in Lean 4.34.0 + Mathlib `5ed29652` — **88 new modules, 583 new declarations** (+ 26 prior dependency modules; 114 modules / 766 declarations total; `0 sorry`, `0` custom axioms)  
> **Series Navigation:** [Series Root](../README.md) · [← Interlude](../INTERLUDE.md) · [← Volume VI](../vol6/README.md) · [Volume VIII →](../vol8/README.md)

---

## Overview / 卷七导读

Volume VII opens Part II by breaking the passive-observation premise shared across Volumes II–VI and the PRH debate: the observation, retention, and disclosure policy $\pi$ itself becomes part of the alignment problem, and Volume I's multi-site cut-blindness obstruction becomes an operational memory tariff.

A controller often needs finer distinctions to act correctly than the predictive learner should see in its training log. If the training log reveals the control state, independent JEPAs can align to the instrument rather than the physical object; if the control state is discarded before acting, no valid signal is measured. We require one fixed orthogonal map $Q_i \in \mathrm{O}(m)$ per trained device (allowing reflections) across time, environments, and actions for *every* tuple of population optima:

- **Spatial cut-blind carry gate (Sections 4–8):** Two multi-site laws share identical histories on every proper subset of sites and identical singular values across every spatial bipartition cut. In one, a public address suffices; in the other, a controller reading $d$ low bits with $p$ early probes and $r$ private bits can act correctly and force alignment iff **$r2^p \ge d$** (one early probe drops peak width from $d$ to $\lceil d/2\rceil$ and lowers mean cost to $\log_2 d + O(1)$ bits).
- **Joint physical reset & disclosure pricing (Sections 11–14):** Solves a joint intervention-and-disclosure tariff where every minimizer must reset on $21/62$ of transitions and leave $3/32$ bits unresolved; feedback achieves exact reset in five moves where every finite prearranged sequence fails; a control tag safe on departure (`0` bits) breaks alignment on arrival (**`0.12617` bits/transition** infimum).
- **Cycles, randomized partial disclosure & clock replay (Sections 17–23):** On a three-device cycle every pair aligns in isolation while sharp three-way error is $3/2$; optimal randomized reporting beats both silence and full reporting; a shared sampling clock forces false alignment (`0 → 2` error under conditional redraw, verified on independent neural fits and controlled replays of the Lorenz–van den Bogert perturbed-walking archive).

## Verification & Build

```powershell
# 1. Run full read-only offline audit (Lean inventory, frozen network fits, rational certificates, gait clock replay)
python -B verify.py

# 2. Rebuild Lean 4.34.0 kernel audit (set MATHLIB_PACKAGES to precompiled Mathlib 5ed29652 packages; see proof/README.md)
python -B check_lean.py

# 3. Rebuild monograph PDF from LaTeX sources (84 pp., 0 warnings)
python -B paper/build.py
```

- **Deliverables:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex) · [`proof/README.md`](proof/README.md) · [`lean-verification.txt`](lean-verification.txt) · [`data/README.md`](data/README.md) (CC-BY-4.0 derived gait archive).
