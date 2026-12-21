# Limits of Platonic Alignment · Volume III

**Physical Modalities and Cross-Environment Reuse**  
*Multisensory tapping and perturbed gait audits, cross-environment obstructions, and finite-sample limits*

**Author:** Guicong Li  
**Series:** [Limits of Platonic Alignment (Vol. I–VI)](../README.md) · **Prev:** [Volume II (`vol2/`)](../vol2/README.md) · **Next:** [Volume IV (`vol4/`)](../vol4/README.md)  
**Primary Deliverables:** [English Monograph PDF (`paper/main.pdf`, 17 pp.)](paper/main.pdf) · [Lean 4 Tapping Bundle (`lean/tapping/`)](lean/tapping/) · [Lean 4 Reuse Bundle (`lean/reuse/`)](lean/reuse/) · [Reproducibility Guide (`lean/REPRODUCE.md`)](lean/REPRODUCE.md)

---

## Overview

Volume III moves from abstract worlds to raw multimodal physical recordings (without pretrained models or added synthetic noise) and develops the mathematical theory of cross-environment readout reuse (`005a` + `006` + `007`). Selected template-variance and cross-environment reuse theorems are verified in Lean 4.34.0 (**7 new modules, 59 new theorem/lemma declarations**, `0 sorry`, `0` custom axioms), complemented by analytic proofs, exact integer congruence/PD certificates, and empirical sensor audits. *(Feature-table dimensions measured here characterize alignable directions on a fixed sensor-feature table, not the count of independent physical degrees of freedom of the world.)*

1. **Physical Audit I — SENS3 Tapping (`005a`, 9 Lean decls + 128 integer congruence checks):**
   - On 50 surface materials and 400 taps (Balasubramanian, Kodak, & Vardar 2024; video, audio, fingernail acceleration; 20 features/view), pure reweighting over the *identical* 8,000 windows flips exact $\varepsilon=0.10$ alignable dimension from **`0 → 1 → 2`** (and exhibits an average-projection false positive at 34.4% contact mass).
   - Shared timing and force templates account for **`80.783%–99.823%`** of every qualified direction's variance (`PhaseBound.lean`); pairwise alignment overstates three-way capacity (2D gap conservatively $\ge 0.01257$ held out; `2 vs. 1` dims at post-hoc display budget $\varepsilon=0.065$, positive across 2,000/2,000 material-block bootstraps).
2. **Physical Audit II — Ten-Subject Perturbed Gait (`006`, exact integer bounds):**
   - Across 2,009 load-confirmed steps from Dana L. Lorenz & Antonie J. van den Bogert (*PeerJ* 2024, Zenodo `10557913`; kinematics, vertical ground reaction forces, EMG; 24 features/view), removing subject/stance/phase templates (`T0 → T2`) drops $\varepsilon=0.10$ capacity from `1 → 0`, exposes a persistent 2D pairwise-vs.-three-way gap (`[0.08474, 0.08478]`; all pairs $\ge 3$ dims vs. three-way `0` under 6 post-rhythm controls at $\varepsilon=0.45$), and uncovers a severe split-half transfer collapse (**`4/40`** passing at $\varepsilon=0.30$).
3. **Cross-Environment Reuse Theory, Obstructions & Complete 20-Cell Anatomy (`007`, 50 Lean decls + 238 strict integer PD checks):**
   - Proves general-$m$ polar separation, 1D ray and quadratic rank-one reformulations, infinite-family Hilbert-space compactness, exact covariance-perturbation angle bounds $\Psi_\delta(D)$, and arbitrary-$L^2$ overlap gluing with cycle compatibility.
   - Constructs an **analytic** 4-environment, 3-view binary world where every 3-env or 2-view free subproblem has error `0`, yet jointly arbitrary nonlinear $L^2$ encoders incur the exact floor **`2 - 2\sqrt{5/6} ≈ 0.17426`** (and shared-sensor pairs `2 - 2\sqrt{7/8} ≈ 0.12917`).
   - Decomposes `006`'s 40 split-half transfers as **`4 + (18 + 2 + 16) = 40`**: `4` passing, **`18`** jointly solvable at $\varepsilon=0.30$ but missed by the first-half top-1 selection, **`2`** sensor-only (requiring target swap), and **`16`** locally infeasible; classifies all **`1,048,575`** nonempty subsets of the 20 gait halves (unique minimal 3-cell conflict `{o02R, o66L, o76R}` at $\varepsilon=0.44$; six minimal 6-/7-cell fixed-target conflicts at $\varepsilon=0.46$; clean same-budget comparison at $\varepsilon=0.45$).
   - Proves a minimax **`1/2`** finite-sample unidentifiability lower bound under identical uniform marginals and per-environment spectra, paired with a finite-resolution Chernoff certification theorem.

## 中文导读：第三卷《真实物理模态与跨环境复用障碍》

本卷整合 `005a`、`006` 与 `007`（17 页），将前两卷的理论落到真实物理多模态数据上，并系统建立跨个体、跨时间复用的数学理论（选定模板方差与跨环境复用命题在 Lean 4.34.0 中核验：7 个新增模块、59 条新增声明；实测边界与整数正定证书详见伴随归档；特征表上的可对齐维数不直接等同于物理世界的独立自由度数）：

- **敲击传感审计（`005a`）**：在 SENS3 视频/声音/加速度 8,000 个相同时间窗上，仅改采样权重就使 $\varepsilon=0.10$ 精确对齐维数从 **0 变为 1 再变为 2**；给出时间模板方差双侧界（`PhaseBound.lean` 9 条 Lean 声明）与两两-三端真差距（保守下界 $\ge 0.01257$）。
- **十人扰动步态审计（`006`）**：在 Dana L. Lorenz 与 Antonie J. van den Bogert 的 2,009 步运动学/力板/肌电数据上逐层扣除时间模板（`T0 → T4`），精确核验二维两两-三端差距（`[0.08474, 0.08478]`；六种身体节律控制下全对 $\ge 3$ 维而三端 0 维），并暴露出同人分半迁移仅 **`4/40`** 通过的复用危机。
- **跨环境复用完整理论与 20 格解剖（`007`，50 条 Lean 声明 + 238 项整数正定证书）**：证明一般维数极分解分离、一维射线/秩一二次等价、无限族紧性、协方差扰动精确角度界 $\Psi_\delta(D)$ 与任意可测函数重叠拼接定理；构造四环境三端**解析**非线性障碍（$2-2\sqrt{5/6}$）；将 40 次分半迁移拆解为 **`4 + (18 + 2 + 16) = 40`**（4 通过 + 18 联合可解但首半选优未命中 + 2 仅共用传感器 + 16 局部不可行），并穷举 20 格全部 **$1{,}048{,}575$** 个非空子集定位出唯一极小三格冲突 `{o02R, o66L, o76R}` 与六组极小六/七格固定目标冲突；最后以有限样本极小极大 $1/2$ 不可识别下界自然衔接第四卷。

---

## Verification & Build

- **Rebuild PDF & Vector Figures:**
  ```powershell
  Set-Location vol3/paper
  python -B figures.py
  python -B build.py
  ```
- **Verify Lean 4 Bundles & Symbolic Finite-World Enumeration** (see [`lean/REPRODUCE.md`](lean/REPRODUCE.md)):
  ```powershell
  Set-Location vol3/lean/tapping
  python -B check_lean.py

  Set-Location ../reuse
  python -B check_lean.py
  python -B sign_world.py
  ```
