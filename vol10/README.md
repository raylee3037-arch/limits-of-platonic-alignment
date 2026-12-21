# Volume X: When Should a Predictive Learner See the Past?

> **Series:** *Limits of Platonic Alignment* (Vol. X of X · Part II Finale)  
> **中文卷名：** 《柏拉图对齐的边界·卷十：预测学习器何时该看见过去？主动披露与跨上下文固定对齐》  
> **Author:** Guicong Li (李桂聪)  
> **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf) (36 pp.)  
> **Formal Verification:** Selected results verified in Lean 4.34.0 + Mathlib `5ed29652` — **20 new modules, 158 new declarations** (+ 2 reused from Vol. IX; 22 modules / 170 declarations total; `0 sorry`, `0` custom axioms)  
> **Series Navigation:** [Series Root](../README.md) · [← Volume IX](../vol9/README.md) · [Interlude](../INTERLUDE.md)

---

## Overview / 卷十导读

Concluding Part II of *Limits of Platonic Alignment*, Volume X moves from fixed passive disclosure channels (Volume IX) to **active control over what a predictive learner sees and when**, yielding both ground-truth-free alignment diagnostics and sharp operational laws for finite-budget suspension controllers:

- **Ground-truth-free two-rate switching test (Sections 1–3):** Two learners sharing a complete public history can agree with zero error on a *distorted* representation. Training at two distinct question-switching probabilities $p \neq q$ eliminates this ambiguity without knowing the true target $H$: under a common interface, cross-model RMS disagreement $\delta$ brackets conditional history bias $\Xi$ via $|p-q|\sqrt{\Xi}/24 \le \delta \le 2\sqrt{\Xi}/3$; across heterogeneous interfaces and all combinations of identity, linear, and arbitrary least-squares predictor heads, exact agreement of even one pair forces every optimum to be faithful.
- **Active disclosure curves & online tie-counter stopping rule (Sections 4–6):** On the cut-blind $V_4$ vs. $\mathbb{Z}_4$ worlds, active selection of completion time and coordinates splits the passive $\theta$-line into three distinct price curves (`0.8125` / `0.728759` / `0.625` extra bits at $\alpha=1,\theta=1/2$). Under finite hardware state budgets $b \in [32^n, 52^n]$, an exact **online tie-counter stopping rule** achieves the Bellman optimum across all budgets and beats every open-loop schedule.
- **Unannounced late questions, deadlines & split vs. merged receivers (Sections 7–9):** When the relation is chosen only *after* writing, full-service conditional entropy in the cyclic world jumps from `5 + 5α/8` to `5 + α` bits (while the split world stays at `4`), and single-object optimal early-reply probability steps sharply across private state budgets **`32 → 52 → 62 → 64`** (`0 → 1/2 → 2/3 → 1`). Irregular release deadlines admit an exact DAG longest-path solution, and two distinct receivers save nearly one bit per object by keeping past answers **split** (`4n+1` bits) rather than **merged** (`5n` bits, characterized by an exact no-$K_{1,3}$-star graph theorem).

## Interactive Controller Demo & Verification

```powershell
# 1. Inspect exact late-question suspension and finite-budget tie-counter actions
python -B policy.py late 62 1 --word 3001
python -B policy.py late 52 1 --word 3001
python -B policy.py peak 2 1904 --past 3001
python -B policy.py rates 1 1/2

# 2. Rebuild and verify all 12 reference tables (geometry, population, 260 channels, 32 duals, 5480 DP budgets, 636 LPs, 8 MIPs, routing menus)
python -B verify.py

# 3. Rebuild Lean 4.34.0 kernel audit (set MATHLIB_PACKAGES to precompiled Mathlib 5ed29652 packages; see Lean.md)
python -B check_lean.py

# 4. Rebuild monograph PDF from LaTeX sources (36 pp., 0 warnings)
python -B paper/build.py
```

- **Deliverables:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex) · [`policy.py`](policy.py) · [`Lean.md`](Lean.md) · [`lean-verification.txt`](lean-verification.txt) · [`REPRODUCE.md`](REPRODUCE.md).
