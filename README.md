# Limits of Platonic Alignment

[![License: MITNC-1.0](https://img.shields.io/badge/License-MITNC--1.0-red.svg)](LICENSE)

**Multi-Site Blindness, Physical Identifiability, and JEPA Training Dynamics**

**Author:** Guicong Li  
**Series Structure:** Six self-contained, progressive monographs. The six volumes include **1,120 new Lean theorem and lemma declarations across 154 modules** (accompanied by 82 reused dependency-closure module copies; 236 `.lean` files total, Lean 4.34.0 / Mathlib `5ed29652`, `0 sorry`, `0` custom axioms). Each volume identifies the formalized statements, the analytic arguments needed to apply them, the computational certificates, and the empirical observations.

> **Core Thesis.** When do independently observed or independently trained views of a world agree up to one *fixed* orthogonal transformation across time, subjects, and environments? Starting from **linear tensor subrank blindness** (Vol. I) and **static nonlinear orthogonal alignment** (Vol. II), moving through **raw multimodal physical sensors and cross-environment reuse** (Vol. III) into **passive identifiability, active observation, and minimal physical intervention** (Vol. IV), and culminating in **dynamic partial-observation JEPAs with learned predictors** (Vol. V) and **near-optimal training dynamics, finite-batch SIGReg instability, topological loss barriers, and a sufficient condition excluding reachability under zero-decay AdamW** (Vol. VI), this series maps the exact mathematical boundaries of Platonic alignment—where it holds, where it breaks, and what remains open for learning dynamics.

### Scope of "Fixed" and What Each Claim Covers

- **Fixed orthogonal maps ($Q_i \in \mathrm{O}(m)$):** Each view or model receives one orthogonal matrix $Q_i \in \mathrm{O}(m)$ (allowing reflections). For any chosen tuple of models, these matrices are fixed across all events, time steps, subjects, and environments; selecting a different tuple of trained fits may select different orthogonal matrices. Additional conditions required to restrict from $\mathrm{O}(m)$ to proper rotations $\mathrm{SO}(m)$ appear separately in Volume VI, Appendix C.2.
- **Three distinct claims:** (i) whether two trained models align with each other, (ii) whether both recover a specified physical representation, and (iii) whether a training algorithm reaches a given low-loss set require separate mathematical and empirical evidence.
- **Capacity vs. physical degrees of freedom:** Neither Volume I's algebraic single-copy tensor subrank $\mathrm{Q}(X)$ nor Volume III's alignable dimension on a fixed sensor-feature table should be read directly as the number of independent physical degrees of freedom of the underlying world.

---

## Reader Roadmap for JEPA Researchers

In their finite-world setting with injective renderings and identity prediction, Balestriero and LeCun's Theorem 1 ([arXiv:2610.39302v1, §2.1](https://arxiv.org/pdf/2610.39302v1#page=3)) assumes a shared positive-pair law and uniqueness of the world optimum up to orthogonal transformations; their Proposition 1 supplies a spectral sufficient condition for this uniqueness. Volume V asks when all independently selected optima agree on the deployment events under heterogeneous observation histories and training laws. Readers primarily interested in JEPA training dynamics can start directly with **Volumes V–VI** and consult Volumes I–IV as needed (Vol. I explains why bipartite summaries miss multi-site differences; Vols. III–IV quantify the physical and statistical cost of certifying alignment from finite observations).

| What you want to determine next | Shortest entry point | Conditions you must check directly |
| :--- | :--- | :--- |
| Can two fixed models align by a single matrix? | **Vol. II** §2, §4; **Vol. V** §1–2 | At matched output width, align event labels and fix the evaluation scale, then compare $F_i F_i^\top$ first (if equal, a single fixed orthogonal alignment exists without requiring whitening; if unequal, evaluate weighted error via Vol. V eq. (6); keeping eigenvalues alone drops directions). |
| After modifying the training objective, do all optima still align? | **Vol. II** §6; **Vol. V** §2, §6–9 | Positive-pair laws, deployment support, cutoff multiplicity, predictor-head class, and hard whitening vs. soft covariance penalties. |
| Can near-optimal solutions drift far from the common orbit? | **Vol. VI** §1–3, §5, §7, §10 | Output scale, perturbed optimal-value bounds, scale-normalized excess $H=(L-L_\star)/q$, single-frame copy branch, and admissible predictors (a single fit's loss cannot replace optimal-value derivatives). |
| Can continuing training from a given checkpoint reach the orbit? | **Vol. VI** Epilogue (pp. 49–51) | Target set, initial moments, update rule, remaining step-size sum, and stochasticity (separate sufficient exclusion bounds from positive-probability vs. almost-sure hitting). |
| Do raw observations supply directions reusable across environments? | **Vol. III** §4–7; **Vol. IV** §2–5 | Whether coefficients, targets, or both are held fixed; which site calibrations and reference readouts are permitted; and which competing worlds the experiment actually distinguishes. |

---

## Series Roadmap

| Volume | Directory | Source Archive | Status & PDF | Core Question & Audited Results |
| :--- | :--- | :--- | :--- | :--- |
| **Vol. I** | [`vol1/`](vol1/README.md) | `002` | Completed ([PDF, 13 pp.](vol1/paper/main.pdf) · [Lean](vol1/lean/REPRODUCE.md)) | **Multi-Site Sharing Blindness Under Identical Cut Spectra.** Exact $d$-vs.-$3$ real local linear subrank gap ($64$ vs. $3$ at $d=64$, acting on coefficient tensors rather than stochastic event decoding) under entrywise identical cut Gram matrices ($d\ge 4$) and independent corresponding pairwise marginals ($d=4^k$, $0$ bits MI); 4-site 7-cut lift; conditional ATG planar gap (raw $d\ge 25$, orthogonalized $d=4^k\ge 64$) & SAC straight-line splice (reduced-matrix rank `8 vs. 4`). Lean 4: **10 new modules, 93 new declarations** (+ 42 reused copies). |
| **Vol. II** | [`vol2/`](vol2/README.md) | `003 + 004` | Completed ([PDF, 18 pp.](vol2/paper/main.pdf) · [Lean](vol2/lean/REPRODUCE.md)) | **Exact and Approximate Orthogonal Alignment for Partial Views.** Arbitrary centered/whitened nonlinear encoders under fixed $Q_i \in \mathrm{O}(m)$; exact Gács–Körner criteria, conference-orbit fragility ($0\le\xi<1$, minimax error $1/2$), and shared-context inversion of Vol. I's orthogonalized $(T,V)$ (total squared error `126 vs. 0` at $m=126$, `1 vs. 0` per coord); encoder-free approximate criteria, analytic 8-state 3-view identical-$\overline{P}$ counterexample splitting average pairwise error $D_{\mathrm{pairs}}$ (`2/3` vs. `1-\sqrt{2}/3`), deterministic nonnegative 3-view grid separations (`0.0082` pairwise vs. `0.0082 / 1.0041` joint; shared spectral JEPA `0` vs. `4/3` *in the limit*, `6/11` vs. `50/33` at $n=9$), and circle semantic gap. Lean 4: **60 new modules, 399 new declarations** (+ 12 reused copies). |
| **Vol. III** | [`vol3/`](vol3/README.md) | `005a + 006 + 007` | Completed ([PDF, 17 pp.](vol3/paper/main.pdf) · [Lean](vol3/lean/REPRODUCE.md)) | **Physical Modalities and Cross-Environment Reuse.** Audits raw multimodal recordings (SENS3 tapping; Dana L. Lorenz & Antonie J. van den Bogert 10-subject perturbed gait) without pretrained models; proves sampling-weight flips (`0 → 2`), held-out contact-window template-variance bounds ($\varepsilon=0.10$, phase $\times$ force), persistent pairwise-vs.-3-way physical gaps ($\ge 0.01257$ held out on SENS3; `[0.08474, 0.08478]` on gait), cross-environment reuse criteria, analytic 4-env 3-view nonlinear floor ($2-2\sqrt{5/6}$), 20-cell gait subset anatomy (`1,048,575` subsets; minimal 3-cell & 6-cell conflicts; `4 + (18 + 2 + 16) = 40` transfer decomposition), and finite-sample unidentifiability. Lean 4: **7 new modules, 59 new declarations** + exact integer PD certificates. |
| **Vol. IV** | [`vol4/`](vol4/README.md) | `008 + 009` | Completed ([PDF, 29 pp.](vol4/paper/main.pdf) · [Lean](vol4/lean/REPRODUCE.md)) | **Passive Identifiability, Active Observation, and Minimal Physical Intervention.** Separates world existence from finite-observation identifiability; distinguishes finite-alphabet passive identifiability from dominated continuous obstructions; establishes site-calibrated parameter orbits, full reference readability on $L^2_0([0,1])$ (single-env counterexample `0` vs. `0.223852`), unknown-memory intervals (`[0.056769, 0.298698]`), 3-bin vs. 4-bin divisibility blind spots, gait 3-link consistency; then develops stateful zero-error control, minimax duality $(1-d_B)/2$, continuous-source revisiting (with bare same-source flag counterexample `1/6` vs. `1/2`), downstream gating vs. destructive do-intervention, Chebyshev imperfect-reset tradeoffs (`214M` vs. `31k` pairs), 8-port lookahead active inference + exact SAC residual-entropy identity, and 179-bit gait active replay. Lean 4: **25 new modules, 149 new declarations** (+ 4 reused copies). |
| **Vol. V** | [`vol5/`](vol5/README.md) | `010` | Completed ([PDF, 26 pp.](vol5/paper/main.pdf) · [Lean](vol5/lean/REPRODUCE.md)) | **Dynamic Partial-Observation JEPAs and the Learned-Predictor Cliff.** Generalizes the JEPA Platonic Representation Theorem by removing both injectivity and identical positive-pair distributions across time and environments; establishes exact labelled-Gram and visible-cutoff criteria, soft-covariance shrinkage mismatch ($1-\sqrt{3}/2$), the 4-state same-spectrum / same-gap / same-difference-spectrum counterexample sweeping $[0, 2]$ (minimal under $p=\nu$, whereas a shared skewed evaluation law $p\neq\nu$ already splits 3 states into `0.444330` vs. `0.623690`), and the unconstrained learned-predictor cliff with sharp Lipschitz scaling $\eta_n L_n^{2d} \to 0$. Lean 4: **19 new modules, 167 new declarations** (+ 20 reused copies). |
| **Vol. VI** | [`vol6/`](vol6/README.md) | `011 + Epilogue` | Completed ([PDF, 51 pp.](vol6/paper/main.pdf) · [Lean](vol6/lean/REPRODUCE.md)) | **Near-Optimal JEPA Training, SIGReg Instability, and Reachability Barriers.** Removes predictor Lipschitz assumptions via perturbed optimal-value derivatives (`HasDerivAt`); proves an open-set gradient-descent escape basin in Lean; separates 8-state grouped limits (two unit vectors, Thm. 14) from 2-frame Gaussian subspace reflections (Thm. 16); shows the **exact $p=0$ orbit is already unique**, while in the sampled two-frame $p=0$ arm all `32/32` fits meet $H=(L-L_\star)/q\le 10^{-3}$ yet `366` of `496` unordered pairs (`12/16` disjoint) have $D_{12}\ge 0.5$; with $1\%$ copying, `0/32` fits meet the same $H_{0.01}\le 10^{-3}$ tolerance, every continuous linear-head model path from any of these 32 endpoints to the target sublevel crosses $H_{0.01} > 0.02$, and a sufficient condition under the stated zero-decay AdamW update excludes reachability for $\sum \alpha \le 0.05052$ (Cor. 24 / eq. (46)); closes on $p_\infty(s)$. Lean 4: **33 new modules, 253 new declarations** (+ 4 reused copies). |
| **Total** | Six volumes | `002`–`011` | **154 pages, 0 warnings** | **154 new Lean 4.34.0 modules · 1,120 new declarations** (+ 82 reused copies; `0 sorry`, `0` custom axioms; Mathlib `5ed29652`). See [`REPRODUCE.md`](REPRODUCE.md). |

### Companion Reference Artifact

Vol. I (`vol1/lean/Splice.lean`) and Vol. IV (`vol4/`) interface with our standalone companion artifact:
- **Guicong Li (December 2026)**, *Non-Submodular Query Pricing in Arithmetic Tensor Geometry: Exact Cutoffs and Quadratic Vanishing* ([`non-submodular-query-pricing-sac`](https://github.com/raylee3037-arch/non-submodular-query-pricing-sac)).

The standalone core Lean modules across Volumes I–VI compile without assuming external ATG or SAC conjectures; conditional propositions quantify over explicit abstract interfaces (`Point`, `Rise.OneGate`), and analytic/empirical steps outside Lean are itemized in each volume's audit section.

---

## 中文总览：《柏拉图对齐的边界》六卷专著系列

**作者：** 李桂聪（Guicong Li）  
**总规模：** 六卷独立成文、层层递进的英文数学专论（共 **154 页**，零编译警告），包含 **154 个新增 Lean 4.34.0 模块、1,120 条新增形式化定理与引理**（另随附 82 个复用依赖模块副本，合计 236 个 `.lean` 文件；0 `sorry`、0 新增公理）。各卷严格区分 Lean 形式化陈述、纸笔解析推导、计算证书与实测结果。

本系列系统回答一个贯穿多模态表征学习、JEPA 柏拉图表征假说与动态系统可识别性的核心问题：**独立观测或独立训练的多端系统，究竟在什么条件下能跨时间、跨个体、跨环境地只差每端一个固定正交变换 $Q_i \in \mathrm{O}(m)$（允许反射；限制至 $\mathrm{SO}(m)$ 见第六卷附录 C.2）而对齐？** 关注 JEPA 训练动力学的读者可直接从第五、六卷切入，按需回查前四卷。

1. **第一卷 [`vol1/`](vol1/README.md)（源自 `002`，13 页）**：*相同切口谱下的多端共享盲区* —— 系数张量上允许负系数的局部线性子秩 $d$ 对 $3$ 分离（$d\ge 4$ 同 Gram，$d=4^k$ 同两两边缘且两两独立）、四端七切口提升、ATG 复平面谱价差（原始对 $d\ge 25$，换基完整摘要对 $d=4^k\ge 64$）与 SAC 直线切口单门障碍（约化秩 8 对 4）（10 新增模块 / 93 条新增 Lean）。
2. **第二卷 [`vol2/`](vol2/README.md)（源自 `003 + 004`，18 页）**：*部分观测下的精确与近似正交对齐* —— 非线性白化编码器与固定正交变换 $Q_i \in \mathrm{O}(m)$ 的精确/近似充要理论、会议矩阵轨道脆弱性（$0\le\xi<1$）、换基 64 维 $(T,V)$ 共享上下文反转（$m=126$ 总均方误差 **126 对 0**，逐维 1 对 0）、8 状态三端同完整 $\overline{P}$ 解析反例（平均成对误差 $D_{\mathrm{pairs}}$ 为 $2/3$ 对 $1-\sqrt{2}/3$）、非负三端确定性网格分离（共享谱 JEPA 极限下 `0` 对 `4/3`，$n=9$ 为 `6/11` 对 `50/33`）与连续圆周语义鸿沟（60 新增模块 / 399 条新增 Lean）。
3. **第三卷 [`vol3/`](vol3/README.md)（源自 `005a + 006 + 007`，17 页）**：*真实物理模态与跨环境复用障碍* —— SENS3 敲击与 Dana L. Lorenz 等人十人扰动步态的无预训练模型实测、采样权重效应（0→2 维）、接触窗口模板方差界、去时间模板后的两两-三端真差距、跨环境复用充要条件、四环境解析非线性障碍（$2-2\sqrt{5/6}$）、20 格全部 $1{,}048{,}575$ 子集极小冲突、`4 + (18 + 2 + 16) = 40` 迁移拆解与有限样本不可识别性（7 新增模块 / 59 条新增 Lean + 整数正定证书）。
4. **第四卷 [`vol4/`](vol4/README.md)（源自 `008 + 009`，29 页）**：*被动可识别性、主动观测与最小物理干预* —— 严格分离“世界允不允许”与“有限观测能否判定”，区分有限字母表与连续分布的被动可识别性；明确参考传感器完整可读性条件（单环境反例 0 对 0.223852）与同源标志携带分区/逆概率权重的必要性（反例 $1/6$ 对 $1/2$）；涵盖按站点校准的置换轨道、未知记忆开关区间、三档/四档整除盲区、步态三处时间联系、有状态零错控制与极小极大对偶、末端门控 vs 破坏性干预、切比雪夫不完美复位权衡（2.14 亿对 vs 3.1 万对）、8 门前瞻主动推断与 SAC 交付熵精确恒等式及步态 179 位主动回放（25 新增模块 / 149 条新增 Lean）。
5. **第五卷 [`vol5/`](vol5/README.md)（源自 `010`，26 页）**：*动态部分观测下的 JEPA 与可学习预测器断崖* —— 拿掉单射与同正样本律假设重写 JEPA 柏拉图表征定理、给出精确内积表与可见截断判据、软协方差收缩失配、极小四状态“同谱同间隙同差谱”反例（限定 $p=\nu$ 时四状态极小；若换用共同偏移评测分布 $p=(1/2,1/4,1/4)\neq\nu$，三状态即分裂为 `0.444330` 对 `0.623690`），以及无约束预测器精确-近优断崖与精确 Lipschitz 稳定律 $\eta_n L_n^{2d}\to 0$（19 新增模块 / 167 条新增 Lean）。
6. **第六卷 [`vol6/`](vol6/README.md)（源自 `011 + Epilogue`，51 页）**：*近优 JEPA 训练、SIGReg 失稳与优化可达性势垒* —— 去掉预测器 Lipschitz 预设的扰动最优值双侧导数判据（`HasDerivAt`）、Lean 开集梯度下降逃逸流域；区分八状态分组极限（两单位向量，定理 14）与双帧高斯任意子空间反射（定理 16）；阐明双帧高斯模型在 $p=0$ 时精确最优轨道本已唯一，而采样无复制组 32 次拟合虽全部满足按 $q$ 归一化的 $H=(L-L_\star)/q\le 10^{-3}$，其 496 个无序对中仍有 366 对偏离（不重叠配对 12/16）；在 1% 复制组，32 次拟合均未满足同一 $H_{0.01}\le 10^{-3}$ 容差，从这 32 个端点中任何一个到目标子水平集的每条连续线性头模型路径都有一处 $H_{0.01}>0.02$，并在给定零权重衰减实数 AdamW 更新下给出 $\sum\alpha \le 0.05052$ 的不可达充分条件（推论 24 / 式 (46)），最终收束于训练可达性概率 $p_\infty(s)$ 的系列开放问题（33 新增模块 / 253 条新增 Lean）。

---

## Repository Layout

```text
.
├── README.md        # Master series overview & JEPA reader roadmap (this file)
├── REPRODUCE.md     # Three-tier reproducibility, Lean 4 verification, and PDF build guide
├── LICENSE          # MIT + NO CLAUDE License (MITNC-1.0 / LicenseRef-MITNC-1.0)
├── .gitignore       # Ignores build/cache artifacts
├── vol1/            # Vol. I   (002): Multi-site subrank blindness
├── vol2/            # Vol. II  (003+004): Static exact & approximate alignment
├── vol3/            # Vol. III (005a+006+007): Physical modalities & cross-env reuse
├── vol4/            # Vol. IV  (008+009): Passive identifiability & active intervention
├── vol5/            # Vol. V   (010): Dynamic partial-observation JEPAs & predictor cliff
└── vol6/            # Vol. VI  (011 + Epilogue): Near-optimal training, SIGReg & barriers
```

Each volume directory `volN/` is self-contained with its own bilingual `README.md`, modular LaTeX sources and compiled `paper/main.pdf`, verbatim SHA-256-audited `lean/` sources, and bundled lightweight numerical verifiers. Raw external sensor datasets, derived empirical archives, and saved neural weights are separated cleanly in [`REPRODUCE.md`](REPRODUCE.md).

---

## License

This repository—including all manuscripts, LaTeX sources, figures, Lean 4 formalizations, scripts, and documentation—is released under the **[MIT + NO CLAUDE License (`MITNC-1.0`)](LICENSE)** (`SPDX-License-Identifier: LicenseRef-MITNC-1.0`, upstream specification: [the-shop/mitnc](https://github.com/the-shop/mitnc)).

- **Permissive for everyone else:** Independent researchers, developers, institutions, and companies may freely copy, modify, redistribute, and build on this work under MIT-style terms (subject to notice and flow-down).
- **Excluded party:** All rights—including text-and-data mining rights under Article 4(3) of EU Directive 2019/790 and equivalent laws—are expressly reserved against **Anthropic, PBC**, its affiliates, personnel acting on its behalf, and Anthropic-operated crawlers, training/evaluation pipelines, models, and products (`Claude`, `Claude Code`, `ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, `anthropic-ai`, and successors).

*Note: Because `MITNC-1.0` excludes a specific entity, it is a source-available license rather than an OSI-approved open-source license.*
