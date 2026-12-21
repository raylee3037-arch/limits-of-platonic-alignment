# Limits of Platonic Alignment · Volume II

**Exact and Approximate Orthogonal Alignment for Partial Views**  
*Intrinsic spectral thresholds, nonnegative three-view obstructions, and partial-view spectral JEPAs*

**Author:** Guicong Li  
**Series:** [Limits of Platonic Alignment (Vol. I–VI)](../README.md) · **Prev:** [Volume I (`vol1/`)](../vol1/README.md) · **Next:** [Volume III (`vol3/`)](../vol3/README.md)  
**Primary Deliverables:** [English Monograph PDF (`paper/main.pdf`, 18 pp.)](paper/main.pdf) · [Lean 4 Exact Bundle (`lean/exact/`)](lean/exact/) · [Lean 4 Approx Bundle (`lean/approx/`)](lean/approx/) · [Reproducibility Guide (`lean/REPRODUCE.md`)](lean/REPRODUCE.md)

---

## Overview

Volume II lifts Volume I's linear tensor subrank obstruction to arbitrary deterministic centered-and-whitened nonlinear encoders aligned by one event-independent orthogonal matrix $Q_i \in \mathrm{O}(m)$ per view (allowing reflections; fixed across events for a chosen tuple of models) across $K$ partial views. Selected finite existence criteria, exact-alignment obstructions, and nonnegative grid separations are verified in Lean 4.34.0 (**60 new modules, 399 new theorem/lemma declarations**, plus 12 reused `Prior/` copies; `0 sorry`, `0` custom axioms); analytic extensions such as the 8-state identical-$\overline{P}$ counterexample (Example 4.5), Proposition 6.3, and the continuous circle analysis are proved analytically and noted explicitly in Section 8.

### Part I — Exact Orthogonal Alignment (`003`, `lean/exact/`: 26 new modules / 149 new declarations)
- **Exact combinatorial capacity:** Exact alignment in $\mathbb{R}^m$ holds iff $m + 1 \le c$, where $c$ is the Gács–Körner common-partition component count (and star supports from a single reference view suffice).
- **Iso-spectral fragility & latent bottlenecks:** On a $d = 2^r$ signed orthogonal conference orbit with identical left cut Grams $d I_d$ and uniform pairwise marginals, exact aligned dimension drops discontinuously from $d-1$ to $0$ for any replacement probability $\xi \in (0,1)$, while minimum per-coordinate MSE remains $2\xi$ (total MSE $2m\xi$). For every $0 \le \xi < 1$, any conditionally independent explanation still requires at least $d$ latent states (at $\xi = 1$ the law is a product and $1$ state suffices). At a known positive replacement rate $\xi$, the two-error sum decays as $q_\xi^N$; without a positive lower bound on $\xi$, uniform finite-sample testing has minimax error $1/2$.
- **Capacity inversion on Volume I's orthogonalized 64-dim $(T,V)$:** Under shared context $(A,J)$ vs. $(A,K)$ (with site $A$ whitened under its weighted marginal), exact whitened dimension is $63$ vs. $126$, and at $m = 126$ total squared error inverts Volume I's subrank ordering (`64 vs. 3`, gap $d-3$) into **`126 vs. 0`** (`1 vs. 0` per coordinate).

### Part II — Approximate Alignment & Spectral JEPAs (`004`, `lean/approx/`: 34 new modules / 250 new declarations)
- **Encoder-free exact criteria & identical-$\overline{P}$ counterexample:** Sharp two-view principal inertia thresholds ($D_{\mathrm{mean}}, D_{\mathrm{dir}}$), multi-view common-target criteria via $C_i(H) = H^* P_i H$ (worst-direction eigenvector attainment), all-pairs quadratic certificate $J(Z) = 2\sum_i \|P_i Z\|_* - \|Z\|_F^2$, and the average-projection $[d_m, 2d_m]$ spectral window for average target error and scaled pairwise error $A = \tfrac{K-1}{2K}D_{\mathrm{pairs}}$. An explicit 8-state, 3-view **analytic** counterexample (Example 4.5, not part of the bundled Lean or Python scripts) constructs two worlds with entrywise identical full average projection $\overline{P}_{\mathcal{V}} = \overline{P}_{\mathcal{W}}$ yet distinct $m=2$ optimal **average pairwise errors** $D_{\mathrm{pairs}}$ of $2/3$ vs. $1 - \sqrt{2}/3 \approx 0.52860$ (opposite feasibility at budget $0.60$).
- **Deterministic nonnegative 3-view worlds:** Two $3 \times n$ grid worlds ($n = 3^q$) share identical cut Grams and pairwise singular spectra; every isolated pair aligns to error $6/(n+2)$ (`0.008208` at $n = 729$), while simultaneous 3-view error splits into **`0.008208` vs. `1.004104`**.
- **Partial-view spectral JEPAs & circle semantic gap:** Exact regret/rotation windows and local compressed-operator $T_i^{\mathrm{loc}}$ tests; on the twin grids under one shared positive-pair graph ($n = 3^q \ge 9$, $\rho = (n-1)/(n+2)$), shared JEPA task error splits as $2-2\rho$ vs. $2-2\rho/3$ (`6/11` vs. `50/33` at $n=9$), approaching **`0` vs. `4/3` in the limit** $n \to \infty$ (free simultaneous pairwise error $2-2\rho$ vs. $2-\rho$). On the irrational circle $(\cos\theta, \cos(\theta-\alpha))$, free Chebyshev alignment reaches `< 10^{-4}` orthogonally to the physical first harmonic (floor `1.27525` for the chosen angles and first-order target).

## 中文导读：第二卷《部分观测下的精确与近似正交对齐》

本卷合并 `003` 与 `004`（18 页），将第一卷的局部线性张量子秩问题推广为任意中心化白化非线性编码器与每端一个固定正交变换 $Q_i \in \mathrm{O}(m)$（允许反射），系统建立静态部分观测下的对齐理论（选定有限判据与网格分离在 Lean 4.34.0 中核验：60 个新增模块、399 条新增声明，随附 12 个复用 `Prior/` 副本；8 状态同 $\overline{P}$ 反例、命题 6.3 与圆周分析为纸笔证明与数值核对）：

- **上篇（精确对齐，`exact/` 26 新模块 / 149 条新增 Lean）**：给出固定 Gram、指定目标纤维与 Gács–Körner 连通分量数 $m+1\le c$ 充要条件；在会议矩阵正交轨道上（同左切口 Gram $dI_d$），对任意替换概率 $\xi \in (0,1)$ 精确维数由 $d-1$ 骤降至 0、最小逐维误差为 $2\xi$、任意 $0\le\xi<1$ 下条件独立潜状态不少于 $d$（$\xi=1$ 退化为乘积分布，1 个状态即足），已知正 $\xi$ 时两类误差之和为 $q_\xi^N$、无正下限时极小极大错误为 $1/2$；将判据施回第一卷换基后的 64 维 $(T,V)$ 揭示共享上下文容量反转（子秩 64 对 3 → $m=126$ 总均方误差 **126 对 0**，逐维 1 对 0）。
- **下篇（近似对齐与谱 JEPA，`approx/` 34 新模块 / 250 条新增 Lean）**：消去全部局部编码器，建立两端 PIC 双阈值、多端共同目标核范数判据、所有配对二次证书与平均投影 $\overline{P}$ 的 $[d_m,2d_m]$ 谱窗口；新增 8 状态三视图反例表明即使整张平均投影算子 $\overline{P}$ 逐项相同，二维最佳平均成对误差仍可分裂为 $2/3$ 对 $1-\sqrt{2}/3\approx 0.52860$；构造纯确定性非负三端网格世界（两两单独误差均为 `0.008208`，三端同时分裂为 **`0.008208` 对 `1.004104`**；共享谱 JEPA 任务在 $n\to\infty$ **极限下**分裂为 **`0` 对 `4/3`**，$n=9$ 时为 `6/11` 对 `50/33`）；并在无理圆周上展示自由近似误差 $<10^{-4}$ 与指定一阶物理基波（下界 `1.27525`）的正交分离。

---

## Verification & Build

- **Rebuild PDF** (requires `pdflatex` + `bibtex`; regenerating vector figures via `figures_exact.py` and `figures_approx.py` additionally requires `reportlab`):
  ```powershell
  Set-Location vol2/paper
  python -B build.py
  ```
- **Verify Lean 4 bundles & numerical scripts** (see [`lean/REPRODUCE.md`](lean/REPRODUCE.md); `approx/examples.py` requires `numpy` and `scipy`):
  ```powershell
  Set-Location vol2/lean/exact
  python -B check.py
  python -B examples.py

  Set-Location ../approx
  python -B check.py
  python -B examples.py
  python -B jepa.py
  ```
