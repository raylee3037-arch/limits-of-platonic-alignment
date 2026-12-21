# Limits of Platonic Alignment · Volume I

**Multi-Site Sharing Blindness Under Identical Cut Spectra**  
*Single-copy tensor subrank, independent pairwise marginals, and planar spectral bounds*

**Author:** Guicong Li  
**Series:** [Limits of Platonic Alignment (Vol. I–X, Part I)](../README.md) · **Next:** [Volume II (`vol2/`)](../vol2/README.md)  
**Primary Deliverables:** [English Monograph PDF (`paper/main.pdf`, 13 pp.)](paper/main.pdf) · [Lean 4 Audit Bundle (`lean/`)](lean/) · [Reproducibility Guide (`lean/REPRODUCE.md`)](lean/REPRODUCE.md) · [Axiom Log (`lean/verification.txt`)](lean/verification.txt)

---

## Overview

Can one-site Gram matrices, complete bipartition singular-value spectra, and all pairwise coordinate marginal distributions decide whether three or more sites share genuine multi-site structure?

Volume I proves an exact linear-synthesis obstruction on real **coefficient tensors** (allowing signed real local linear maps—not single-event deterministic stochastic readouts from $\pi_X$, which pairwise independence forces to be constant, and not a count of independent physical world degrees of freedom): for every integer $d \ge 4$, the raw pair $(D,U)$ matches all three one-site Gram matrices with single-copy subrank $d$ vs. $3$, and for every power of four $d = 4^k$ ($k \ge 1$, e.g. $d = 64$), the orthogonalized pair $(T,V)$ additionally matches all three corresponding pairwise coordinate marginals with zero pairwise mutual information:

| Property ($d = 64$, three sites) | Weighted Diagonal $T$ | Little CW Tensor $V$ |
| :--- | ---: | ---: |
| Rank of every bipartition unfolding | 64 | 64 |
| Complete singular values per cut | $\sqrt{63}\;(\times 1),\;\sqrt{2}\;(\times 63)$ | $\sqrt{63}\;(\times 1),\;\sqrt{2}\;(\times 63)$ |
| All three one-site Gram matrices | Entrywise identical | Entrywise identical |
| All three pairwise mutual informations | 0 bits | 0 bits |
| **Single-copy tensor subrank $\mathrm{Q}$** | **64** | **3** |
| Planar price $\mathcal{P}$ on unit triangle (conditional ATG) | 9 | $\le 8.354724$ |

- **Four-site extension (Section 5):** Attaching an independent $d$-state wire to site $A$ lifts $(D,U)$ ($d \ge 4$) to $d^2 \times d \times d \times d$ tensors matching all **7** unordered nontrivial bipartition spectra, and lifts $(T,V)$ ($d = 4^k$) to match all **7** cuts and all **6** corresponding coordinate-pair marginals (with $(A,D')$ sharing $\log_2 d$ bits and the other five pairs independent) while preserving $\mathrm{Q} = d$ vs. $3$.
- **Conditional geometric obstructions (Section 6):** Under explicit ATG complex planar spectral rules (base-2 logs), the raw equal-Gram pair $(D,U)$ separates by $\mathcal{P}(D) - \mathcal{P}(U) \ge \tfrac{1}{2}\log_2[d^3/(27(d-1)^2)] > 0$ for all $d \ge 25$, while the orthogonalized full-summary-blind pair $(T,V)$ inherits this gap for all $d = 4^k \ge 64$. A separate binary multiplication splice matches every straight-line cut up to line-dependent row/column permutations while separating reduced-matrix ranks ($8$ vs. $4$, i.e. $8\,\mathrm{rank}(F)$ vs. $4\,\mathrm{rank}(F)$ on the full unfolding) on a non-straight-line cut, and inherits a verified conditional SAC net-increment separation ($> 31 K_s / 128$, natural logs) via `Rise.half_gap` from our companion artifact ([`non-submodular-query-pricing-sac`](https://github.com/raylee3037-arch/non-submodular-query-pricing-sac)).
- **Verification scope (Section 7.2):** Selected finite linear-algebraic, marginal, impossibility, and conditional-interface statements are verified in Lean 4.34.0 (**10 new modules, 93 new theorem/lemma declarations**, plus 42 reused `prior/` modules; `0 sorry`, `0` custom axioms). External ATG/SAC pricing interpretations remain explicit interfaces rather than global axioms.

## 中文导读：第一卷《相同切口谱下的多端共享盲区》

本卷为《柏拉图对齐的边界》十卷系列开篇（第一卷，13 页），在**系数张量的单拷贝局部线性提取（实张量子秩 $\mathrm{Q}$，允许负系数）**层面上严格证明：即使把所有二分切口的完整奇异值谱、逐项单端 Gram 矩阵以及全部对应两两坐标联合分布（互信息全为 0 比特）全部交给诊断器，只要诊断器仅依赖这些摘要（且训练辅助信息不泄露待测身份），仍无法回答“三端能否通过局部线性映射合成四值对角张量”这一是非题。注意此处不是从 $\pi_X$ 抽样后的逐事件确定性读出（两两独立会直接迫使任何共享确定性函数为常数），代数子秩 $\mathrm{Q}$ 也不是物理世界的独立自由度数。

- 原始对 $(D,U)$ 对任意整数 $d \ge 4$ 匹配三份 Gram 矩阵并保持 $d$ 对 $3$ 的子秩差；换基对 $(T,V)$ 对任意 $d = 4^k$（如 $d = 64$）额外匹配三张对应两两边缘表且全部两两独立（任何仅依赖上述摘要的预测器最坏误差下界为 $(d-3)/2$，在 $d = 64$ 时为 $30.5$）。
- 四端扩展覆盖全部 7 种非平凡二分切口；在 $d = 4^k$ 下同时匹配全部 6 份对应两两分布（导线端 $(A,D')$ 共享 $\log_2 d$ 比特，其余五对独立），保持同样的 $d$ 对 $3$ 间隙。
- 在显式前提接口下补充 ATG 复平面谱价差（原始对 $(D,U)$ 自 $d \ge 25$ 起成立，含两两边缘的完整摘要下界适用于 $d = 4^k \ge 64$ 的 $(T,V)$）与 SAC 直线切口单门障碍（非直线切口约化秩 8 对 4，完整展开乘公共因子 $F$ 的秩）。
- 本卷有限线性代数、边缘分布、不可能性与条件接口命题已在 Lean 4.34.0 + Mathlib 中核验（10 个新增模块、93 条新增定理与引理，随附 42 个复用 `prior/` 模块；0 `sorry`、0 新增公理）；外部 ATG/SAC 定价解释以显式接口保留。

---

## Verification & Build

- **Rebuild PDF** (requires `pdflatex` + `bibtex`):
  ```powershell
  Set-Location vol1/paper
  python -B build.py
  ```
- **Verify Lean 4 proofs** (Lean 4.34.0, Mathlib `5ed29652`, 10 core modules + 42 `prior/` modules):
  ```powershell
  Set-Location vol1/lean
  python -B check.py         # Full audit (all 93 declarations + Rise.half_gap)
  python -B check.py --core  # Standalone 9 modules without companion SAC link
  ```
- **Directory structure:**
  - `paper/`: Modular LaTeX sources (`preamble.tex`, `macros.tex`, `refs.bib`, `main.tex`, `sections/01_intro.tex`–`07_scope_formal.tex`), vector figures (`figures/slices.pdf`, `figures/mixed.pdf`, `figures.py`), `build.py`, and compiled `main.pdf`.
  - `lean/`: Verbatim SHA-256-audited Lean 4 modules (`Separation.lean`, `Cuts.lean`, `Sharing.lean`, `Change.lean`, `Frames.lean`, `Margins.lean`, `Four.lean`, `Gate.lean`, `Planar.lean`, `Splice.lean`, `prior/*.lean`), `check.py`, `lakefile.toml`, `lean-toolchain`, `verification.txt`, and `REPRODUCE.md`.
