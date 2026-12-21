# Limits of Platonic Alignment

[![License: MITNC-1.0](https://img.shields.io/badge/License-MITNC--1.0-red.svg)](LICENSE)

**Part I: Multi-Site Blindness, Physical Identifiability, and JEPA Training Dynamics (Vols. I–VI)**  
**Part II: Active Observation, Private Suspension, and Conditional Reactivation (Vols. VII–X)**

**[3-minute zero-math guide (ELI5)](NO_BRAIN_NEEDED_GUIDE.md#the-my-brain-is-fried-guide)** · [Technical workbook](READING_GUIDE.md#start-with-a-grey-rat) · [JEPA researchers](READING_GUIDE.md#jepa-researchers) · [ML engineers](READING_GUIDE.md#ml-engineers) · [Guide for LLMs](LLM_READING_GUIDE.md#english-start)  
**[我有严重的智力障碍版指南（3分钟人话）](NO_BRAIN_NEEDED_GUIDE.md#我有严重的智力障碍直接给我讲人话)** · [硬核阅读指南](READING_GUIDE.md#先看一只灰老鼠) · [JEPA 研究者](READING_GUIDE.md#jepa-研究者) · [机器学习工程师](READING_GUIDE.md#机器学习工程师) · [给 LLM 的独立指南](LLM_READING_GUIDE.md#中文开局)

**Author:** Guicong Li (李桂聪)  
**Series Scale:** Ten progressive, self-contained monographs (**377 pages**, zero LaTeX layout warnings) accompanied by **344 new Lean 4.34.0 modules and 2,336 new verified theorem/lemma declarations** (460 `.lean` files total including 116 reused dependency-closure copies; `0 sorry`, `0` custom axioms; Mathlib `5ed29652`), plus bundled offline verification harnesses and interactive controller demos.

> **Core Thesis (From Left to Right).** When do independently observed or independently trained views of a world agree up to one *fixed* orthogonal transformation $Q_i \in \mathrm{O}(m)$ across time, subjects, environments, and changing questions?
> - **Part I (Volumes I–VI, Passive / Fixed Observation):** Starting from **multi-site cut-blindness** (Vol. I) and **static nonlinear orthogonal alignment** (Vol. II), moving through **raw multimodal physical sensors and cross-environment reuse** (Vol. III) into **passive identifiability and minimal physical intervention** (Vol. IV), and culminating in **dynamic partial-observation JEPAs with learned predictors** (Vol. V) and **near-optimal training dynamics, finite-batch SIGReg instability, topological loss barriers, and a sufficient condition excluding reachability under zero-decay AdamW** (Vol. VI).
> - **[Interlude (`INTERLUDE.md` / 中场杂谈)](INTERLUDE.md):** Steps back to examine the shared passive-observation premise underlying both sides of *Debates of the Platonic Representation Hypothesis* (December 2026) and Part I—and takes Volume I's multi-site cut-blindness obstruction off the wall.
> - **Part II (Volumes VII–X, Active Observation, Suspension & Conditional Reactivation):** Brings the observation, retention, and disclosure policy itself into the alignment problem—proving sharp private-memory gates and departure/arrival asymmetries under **active observation** (Vol. VII), separating static distance tables from conditional readouts across **changing similarity criteria** (Vol. VIII, including real human TPIPS judgments), establishing **causal-disclosure pricing and `(Past, Present, Future)` three-way reactivation capacity** (Vol. IX), and culminating in **ground-truth-free two-rate alignment tests, finite-budget online tie-counter stopping rules, unannounced late-question thresholds, and split vs. merged multi-receiver history** (Vol. X).

### Scope of "Fixed" and What Each Claim Covers

- **Fixed orthogonal maps ($Q_i \in \mathrm{O}(m)$):** Each view or model receives one orthogonal matrix $Q_i \in \mathrm{O}(m)$ (allowing reflections). For any chosen tuple of models, these matrices are fixed across all events, time steps, subjects, environments, and questions; selecting a different tuple of trained fits may select different orthogonal matrices. Additional conditions required to restrict from $\mathrm{O}(m)$ to proper rotations $\mathrm{SO}(m)$ appear in Volume VI, Appendix C.2.
- **Three distinct claims:** (i) whether two trained models align with each other, (ii) whether both recover a specified physical representation, and (iii) whether a training algorithm reaches a given low-loss set require separate mathematical and empirical evidence.
- **Capacity vs. physical degrees of freedom:** Neither Volume I's algebraic single-copy tensor subrank $\mathrm{Q}(X)$ nor Volume III's alignable dimension on a fixed sensor-feature table should be read directly as the number of independent physical degrees of freedom of the underlying world.

---

## Reader Roadmap (JEPA, Active Observation & Representation Geometry)

In their finite-world setting with injective renderings and identity prediction, Balestriero and LeCun's Theorem 1 ([arXiv:2610.39302v1, §2.1](https://arxiv.org/pdf/2610.39302v1#page=3)) assumes a shared positive-pair law and uniqueness of the world optimum up to orthogonal transformations; their Proposition 1 supplies a spectral sufficient condition for this uniqueness. Readers primarily interested in passive JEPA training dynamics can start with **Volumes V–VI**; readers interested in active observation, multiple similarity senses (*PRH Debates* Fig. 4), private suspension, and conditional reactivation can jump straight to **[`INTERLUDE.md`](INTERLUDE.md)** and **Volumes VII–X**.

| What you want to determine next | Shortest entry point | Key results & conditions |
| :--- | :--- | :--- |
| Can two fixed models align by a single matrix? | **Vol. II** §2, §4; **Vol. V** §1–2 | Compare event-aligned row Gram matrices $F_i F_i^\top$ at fixed evaluation scale (eigenvalues alone drop directions). |
| After modifying the training objective, do all optima still align? | **Vol. II** §6; **Vol. V** §2, §6–9 | Positive-pair laws, deployment support, cutoff multiplicity, predictor-head class, and hard whitening vs. soft covariance penalties. |
| Can near-optimal solutions drift far from the common orbit, or get trapped? | **Vol. VI** §1–3, §5, §7, §10, Epilogue | Exact $p=0$ orbit is already unique yet `366/496` pairs drift; $1\%$ copy restores stability but introduces $H_{0.01}>0.02$ barriers and zero-decay AdamW step-size exclusion ($\sum\alpha \le 0.05052$). |
| Do raw physical observations supply directions reusable across environments? | **Vol. III** §4–7; **Vol. IV** §2–5 | Sampling-weight flips (`0→2`), held-out pairwise-vs.-3-way physical gaps, 20-cell gait conflicts, and site-calibrated identifiability. |
| What happens when a controller needs finer state than the trainer should see? | **Vol. VII** (`vol7/`) | Cut-blind carry gate $r2^p\ge d$; departure (`0` bits) vs. arrival (`0.12617` bits) tag asymmetry; randomized disclosure beats deterministic policies; shared-clock false alignment (`0→2`). |
| Can one fixed $R \in \mathrm{O}(m)$ survive changing similarity criteria (apple / elephant / rat)? | **Vol. VIII** (`vol8/`) | Separates single static table (`6,082/17,538` forced errors, `11` tables on human TPIPS) from conditional readouts; cut-blind $V_4$ vs. $\mathbb{Z}_4$ (`4n` vs. `5n` bits); `150×150` full-spectrum $O(2)$ blind spot. |
| Does fixed positive tolerance erase cut-blind suspension costs, and how does 3-way reactivation scale? | **Vol. IX** (`vol9/`) | Universal batch collapse reversed continuously by causal public history disclosure (`4` vs. `4+\theta` vs. `5` bits/item); `(Past, Present, Future)` 3-tensor capacity, $\gamma=1/\sqrt{2}$ phase transition, and ATG collinear spectral rates. |
| How to detect shared distortion without ground truth, and when to stop answering early? | **Vol. X** (`vol10/`) | Two-rate switching test ($p\neq q$) certifies faithfulness across heterogeneous heads; exact online tie-counter stopping rule for $b\in[32^n,52^n]$; late-question thresholds `32→52→62→64`; split (`4n+1`) vs. merged (`5n`) multi-receiver history. |

---

## Complete Series Roadmap (Volumes I–X)

### Part I — Passive Observation, Physical Identifiability, and JEPA Training Dynamics

| Volume | Directory | Compiled PDF | Lean 4.34.0 Scope | Core Question & Audited Results |
| :--- | :--- | :--- | ---: | :--- |
| **Vol. I** | [`vol1/`](vol1/README.md) | [PDF, 13 pp.](vol1/paper/main.pdf) | **10 new mod / 93 decls** (+ 42 prior) | **Multi-Site Sharing Blindness Under Identical Cut Spectra.** Exact $d$-vs.-$3$ real local linear subrank gap ($64$ vs. $3$ at $d=64$) under entrywise identical cut Gram matrices ($d\ge 4$) and independent pairwise marginals ($d=4^k$, $0$ bits MI); 4-site 7-cut lift; conditional ATG planar gap & SAC straight-line splice (reduced rank `8 vs. 4`). |
| **Vol. II** | [`vol2/`](vol2/README.md) | [PDF, 18 pp.](vol2/paper/main.pdf) | **60 new mod / 399 decls** (+ 12 prior) | **Exact and Approximate Orthogonal Alignment for Partial Views.** Arbitrary centered/whitened nonlinear encoders under fixed $Q_i \in \mathrm{O}(m)$; Gács–Körner criteria, conference-orbit fragility ($0\le\xi<1$), shared-context inversion of Vol. I's $(T,V)$ (`126 vs. 0` total MSE), analytic 8-state identical-$\overline{P}$ counterexample (`2/3` vs. `1-\sqrt{2}/3`), nonnegative 3-view grid separations (shared spectral JEPA `0` vs. `4/3` in the limit), and circle semantic gap. |
| **Vol. III** | [`vol3/`](vol3/README.md) | [PDF, 17 pp.](vol3/paper/main.pdf) | **7 new mod / 59 decls** + int. certs | **Physical Modalities and Cross-Environment Reuse.** Audits raw SENS3 tapping and Lorenz–van den Bogert 10-subject perturbed gait without pretrained models; sampling-weight flips (`0→2`), template-variance bounds, held-out pairwise-vs.-3-way gaps, analytic 4-env 3-view nonlinear floor ($2-2\sqrt{5/6}$), exhaustive $1{,}048{,}575$-subset 20-cell gait anatomy, `4+(18+2+16)=40` transfer split, and finite-sample unidentifiability. |
| **Vol. IV** | [`vol4/`](vol4/README.md) | [PDF, 29 pp.](vol4/paper/main.pdf) | **25 new mod / 149 decls** (+ 4 prior) | **Passive Identifiability, Active Observation, and Minimal Physical Intervention.** Separates world existence from finite-observation identifiability; finite-alphabet vs. continuous obstructions, site-calibrated orbits, full reference readability (`0` vs. `0.223852`), bare same-source flag counterexample (`1/6` vs. `1/2`), downstream gating vs. destructive do-intervention, Chebyshev imperfect-reset tradeoffs (`214M` vs. `31k` pairs), 8-port lookahead active inference + SAC delivery duality, and 179-bit gait active replay. |
| **Vol. V** | [`vol5/`](vol5/README.md) | [PDF, 26 pp.](vol5/paper/main.pdf) | **19 new mod / 167 decls** (+ 20 prior) | **Dynamic Partial-Observation JEPAs and the Learned-Predictor Cliff.** Removes injectivity and shared positive-pair laws from the JEPA Platonic Representation Theorem; exact labelled-Gram & visible-cutoff criteria, soft-covariance shrinkage mismatch ($1-\sqrt{3}/2$), minimal 4-state same-spectrum/same-gap/same-difference-spectrum counterexample sweeping $[0,2]$ under $p=\nu$ (3 states split under $p\neq\nu$), and unconstrained learned-predictor cliff with sharp Lipschitz scaling $\eta_n L_n^{2d}\to 0$. |
| **Vol. VI** | [`vol6/`](vol6/README.md) | [PDF, 51 pp.](vol6/paper/main.pdf) | **33 new mod / 253 decls** (+ 4 prior) | **Near-Optimal JEPA Training, SIGReg Instability, and Reachability Barriers.** Perturbed optimal-value derivatives (`HasDerivAt`); open-set GD escape basin; exact $p=0$ orbit is already unique yet `366/496` pairs drift (`D_{12}\ge 0.5`) at $H=(L-L_\star)/q\le 10^{-3}$; $1\%$ copy restores stability while every continuous linear-head path from the `32` fits crosses $H_{0.01}>0.02$; sufficient zero-decay AdamW exclusion for $\sum\alpha\le 0.05052$; closes Part I on $p_\infty(s)$. |
| **Part I Subtotal** | `vol1/`–`vol6/` | **154 pages, 0 warnings** | **154 new mod / 1,120 decls** (+ 82 prior) | 236 `.lean` files total. |

### Interlude — Turning Right

| Entry | Path | Format | Role |
| :--- | :--- | :--- | :--- |
| **Interlude** | [`INTERLUDE.md`](INTERLUDE.md) | Bilingual essay (中文原文 + English) | **Chekhov's Gun & Turning Right:** Honest retrospective on Volume I's unfired cut-blindness gun and *Debates of the Platonic Representation Hypothesis* (Dec 2026), breaking the passive-observation premise shared across Part I and the PRH debate. |

### Part II — Active Observation, Private Suspension, and Conditional Reactivation

| Volume | Directory | Compiled PDF | Lean 4.34.0 Scope | Core Question & Audited Results |
| :--- | :--- | :--- | ---: | :--- |
| **Vol. VII** | [`vol7/`](vol7/README.md) | [PDF, 84 pp.](vol7/paper/main.pdf) | **88 new mod / 583 decls** (+ 26 prior) | **What Must the Controller Keep? Active Observation & the Suspension Tariff.** Spatial cut-blind carry gate $r2^p\ge d$; 6-wire local reset tariff $\frac{3}{32}+\beta\frac{21}{62}$; departure (`0` bits) vs. arrival (`0.12617` bits) tag asymmetry; randomized partial disclosure beating deterministic active inference; shared-clock false alignment (`0→2` error under conditional redraw on synthetic & real walking-archive replays). |
| **Vol. VIII** | [`vol8/`](vol8/README.md) | [PDF, 73 pp.](vol8/paper/main.pdf) | **60 new mod / 341 decls** (+ 6 prior) | **When Similarity Changes: Multiple Relations & Reactivable Suspension.** Formalizes *PRH Debates* Fig. 4 (apple / elephant / rat); TPIPS human behavioral benchmark (`6,082/17,538` forced single-table errors, exact chromatic number `11` tables / `5` unanimous); early-write angular thresholds (`15.48°/16.68°/20.45°`); cut-blind $V_4$ vs. $\mathbb{Z}_4$ exact pricing (`4n` vs. `5n` bits, single-bit penalty $(1+o(1))6^{-n}$) and batch collapse (`4n+O(1)`); `150×150` full-spectrum $O(2)$ blind spot; $\lceil nm/2\rceil$ directional bridges with $\sqrt{\delta}$ stability. |
| **Vol. IX** | [`vol9/`](vol9/README.md) | [PDF, 30 pp.](vol9/paper/main.pdf) | **22 new mod / 134 decls** | **Private Memory and Three-Way Reactivation.** Proves batch approximate collapse is universal—then restores the exact cut-blind gap (`4` vs. `4+\theta` vs. `5` bits/item at fixed width 3) via causal public history disclosure $\theta$; proves `(Past, Present, Future)` 3-tensor reactivation bounds, exact 4-state crosstalk threshold $\varepsilon_0 \approx 0.79879$ (`0.42244` bits), sharp carry-gate phase transition $\gamma=1/\sqrt{2}$, ATG collinear spectral rates ($2\sqrt{N}$ / $1+2\sqrt{N}$), and fixed-gain polynomial degree split ($j_D=2$ vs. $j_R=1$). |
| **Vol. X** | [`vol10/`](vol10/README.md) | [PDF, 36 pp.](vol10/paper/main.pdf) | **20 new mod / 158 decls** (+ 2 prior) | **When Should a Predictive Learner See the Past? Active Disclosure & Cross-Context Alignment.** Ground-truth-free two-rate switching test ($p\neq q$) certifying faithfulness across heterogeneous interfaces and predictor heads; three active disclosure curves (`0.8125` / `0.728759` / `0.625` bits at $\alpha=1,\theta=1/2$); exact online tie-counter stopping rule for $b\in[32^n,52^n]$; unannounced late-question thresholds `32→52→62→64` and `5+\alpha` vs. `5+5\alpha/8` rate gap; deadline DAG longest-path optimum; split (`4n+1`) vs. merged (`5n`) multi-receiver history (no-$K_{1,3}$-star theorem); interactive [`policy.py`](vol10/policy.py). |
| **Part II Subtotal** | `vol7/`–`vol10/` | **223 pages, 0 warnings** | **190 new mod / 1,216 decls** (+ 34 prior) | 224 `.lean` files total + four one-command `verify.py` suites. |
| **Full Series Total** | **10 volumes + Interlude** | **377 pages, 0 warnings** | **344 new mod / 2,336 decls** (460 `.lean` files) | Lean 4.34.0 / Mathlib `5ed29652`, `0 sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only. See [`REPRODUCE.md`](REPRODUCE.md). |

### Companion Reference Artifact

Vol. I (`vol1/lean/Splice.lean`), Vol. IV (`vol4/`), Vol. VII (`vol7/`), and Vol. IX (`vol9/`) interface with our standalone companion artifact:
- **Guicong Li (December 2026)**, *Non-Submodular Query Pricing in Arithmetic Tensor Geometry: Exact Cutoffs and Quadratic Vanishing* ([`non-submodular-query-pricing-sac`](https://github.com/raylee3037-arch/non-submodular-query-pricing-sac)).

The standalone core Lean modules across Volumes I–X compile without assuming external ATG or SAC conjectures; conditional propositions quantify over explicit abstract interfaces, and analytic/empirical steps outside Lean are itemized in each volume's verification scope.

---

## 中文总览：《柏拉图对齐的边界》十卷专著系列（上半场 + 中场杂谈 + 下半场）

第一次读这套论文，想不看公式 3 分钟听懂人话，直接点[我有严重的智力障碍版指南](NO_BRAIN_NEEDED_GUIDE.md#我有严重的智力障碍直接给我讲人话)；想动手推公式或跑实验，从[灰老鼠的两道题](READING_GUIDE.md#先看一只灰老鼠)开始；要让模型协助续推，复制[短说明](LLM_READING_GUIDE.md#可复制的短说明)并附上相应章节。

**作者：** 李桂聪（Guicong Li）  
**全系列规模：** 十卷独立成文、层层递进的英文数学专论（共 **377 页**，零版面编译警告），包含 **344 个新增 Lean 4.34.0 模块、2,336 条新增形式化定理与引理**（另随附 116 个复用依赖副本，合计 460 个 `.lean` 文件；0 `sorry`、0 新增公理）。各卷严格区分 Lean 形式化陈述、纸笔解析推导、计算证书与实测结果。

### 上半场（第一至六卷，154 页 · 154 新增模块 / 1,120 条声明）：被动观测、物理可识别性与 JEPA 训练动力学
1. **第一卷 [`vol1/`](vol1/README.md)（13 页）**：*相同切口谱下的多端共享盲区* —— 系数张量单拷贝局部线性子秩 $d$ 对 $3$ 分离（$d\ge 4$ 同 Gram，$d=4^k$ 同两两边缘且两两独立）、四端七切口提升、ATG 复平面谱价差与 SAC 直线切口单门障碍（10 新增模块 / 93 条 Lean）。
2. **第二卷 [`vol2/`](vol2/README.md)（18 页）**：*部分观测下的精确与近似正交对齐* —— 非线性白化编码器与固定 $Q_i \in \mathrm{O}(m)$ 充要理论、会议矩阵脆弱性、第一卷换基 $(T,V)$ 共享上下文反转（`126` 对 `0`）、8 状态同完整 $\overline{P}$ 反例、非负三端确定性网格分离（共享谱 JEPA 极限 `0` 对 `4/3`）与圆周语义鸿沟（60 新增模块 / 399 条 Lean）。
3. **第三卷 [`vol3/`](vol3/README.md)（17 页）**：*真实物理模态与跨环境复用障碍* —— SENS3 敲击与 Lorenz–van den Bogert 十人扰动步态的无预训练实测、采样权重翻维（0→2）、去时间模板后的两两-三端差距、跨环境复用充要条件与四环境解析障碍（$2-2\sqrt{5/6}$）、20 格全部 $1{,}048{,}575$ 子集极小冲突、`4+(18+2+16)=40` 迁移拆解与有限样本不可识别性（7 新增模块 / 59 条 Lean）。
4. **第四卷 [`vol4/`](vol4/README.md)（29 页）**：*被动可识别性、主动观测与最小物理干预* —— 严格分离“世界允不允许”与“有限观测能否判定”；参考传感器可读性与同源标志权重反例、按站点校准置换轨道、有状态零错控制与极小极大对偶、末端门控 vs 破坏性干预、切比雪夫不完美复位权衡（2.14 亿对 vs 3.1 万对）、8 门前瞻主动推断 + SAC 交付对偶及步态 179 位主动回放（25 新增模块 / 149 条 Lean）。
5. **第五卷 [`vol5/`](vol5/README.md)（26 页）**：*动态部分观测下的 JEPA 与可学习预测器断崖* —— 拿掉单射与同正样本律重写 JEPA 柏拉图表征定理、精确内积表与可见截断判据、软协方差收缩失配、极小四状态“同谱同间隙同差谱”反例（限定 $p=\nu$；偏移评测下三状态即分裂）及可学习预测器精确-近优断崖与精确 Lipschitz 稳定律 $\eta_n L_n^{2d}\to 0$（19 新增模块 / 167 条 Lean）。
6. **第六卷 [`vol6/`](vol6/README.md)（51 页）**：*近优 JEPA 训练、SIGReg 失稳与优化可达性势垒* —— 去掉 Lipschitz 预设的扰动最优值双侧导数判据（`HasDerivAt`）、开集梯度下降逃逸流域；阐明双帧高斯模型 $p=0$ 精确最优轨道本已唯一但近优 `366/496` 对偏离，1% 复制恢复稳定却引入 $H_{0.01}>0.02$ 势垒与零衰减 AdamW 步长排除（$\sum\alpha \le 0.05052$），以可达性开放问题 $p_\infty(s)$ 收束上半场（33 新增模块 / 253 条 Lean）。

### 中场转折：[`INTERLUDE.md`（中场杂谈）](INTERLUDE.md)
从文学创作里的“契诃夫之枪”出发，坦诚复盘第一卷在前六卷里的悬空位置与 *Debates of the Platonic Representation Hypothesis*（2026 年 12 月）的重合点，指出整场辩论共同默认的被动静态前提——从“向左转”彻底切入“向右转”。

### 下半场（第七至十卷，223 页 · 190 新增模块 / 1,216 条声明）：主动观测、私有悬置与条件再激活
7. **第七卷 [`vol7/`](vol7/README.md)（84 页）**：*控制器必须留下什么？主动观测与固定对齐的悬置代价* —— 同空间切口谱双世界把公开地址与硬私有门限 $r2^p\ge d$ 劈开；离场帧（0 位）与抵达帧（0.12617 位）控制标记不对称；随机部分披露严格胜过静默与确定性主动推断；共享时钟假对齐在条件重抽下从 0 翻至 2（含真实步态窗口受控回放）（88 新增模块 / 583 条 Lean）。
8. **第八卷 [`vol8/`](vol8/README.md)（73 页）**：*当相似性随语境改变：多关系下的悬置与单正交对齐* —— 正面形式化 *PRH Debates* Fig. 4（红苹果/灰大象/灰老鼠）；在 TPIPS 真实人类三元组上证明单一静态表必然产生 `6,082 / 17,538` 次错判（精确色数 11 张表）；在同真子集边缘与同全切口谱的 $V_4$ vs $\mathbb{Z}_4$ 双世界上精确给出 $4n$ 对 $5n$ 位私有悬置价差并指出整批固定正容差下的近似塌缩；补出 `150×150` 全训练算子同谱 $O(2)$ 反射盲区与 $\lceil nm/2\rceil$ 桥接稳定性（60 新增模块 / 341 条 Lean）。
9. **第九卷 [`vol9/`](vol9/README.md)（30 页）**：*有限悬置与三阶再激活容量* —— 先证明整批近似塌缩具有普遍性，再证明只要旧答案按比例 $\theta$ 进入后续因果公开历史，固定正容差与固定三列宽度下 $V_4/\mathbb{Z}_4$ 价差立即连续恢复为 `4` 对 `4+\theta` 对 `5` 位/件；建立 `(过去, 现在, 未来)` 三阶张量再激活容量理论、精确四态串扰临界点 $\varepsilon_0\approx 0.79879$（`0.42244` 位）、进位门增益相变 $\gamma=1/\sqrt{2}$、ATG 共线谱价（$2\sqrt{N}$ / $1+2\sqrt{N}$）与固定增益多项式阶数分裂（22 新增模块 / 134 条 Lean）。
10. **第十卷 [`vol10/`](vol10/README.md)（36 页）**：*预测学习器何时该看见过去？主动披露与跨上下文固定对齐* —— 提出**免真值双换题率检验**（$p\neq q$ 无需知道目标 $H$ 即可筛出共同偏离，兼容异构接口与三类预测头）；在有限存储预算 $b\in[32^n,52^n]$ 下证明精确**在线平局计数停止律**；给出写入后随机选题时的单件状态阶梯门槛 `32→52→62→64` 及 `5+\alpha` 对 `5+5\alpha/8` 率差；建立不规则截止期 DAG 最长路与双接收端拆分（`4n+1`）vs 合并（`5n`）历史的无 $K_{1,3}$ 星图定理；附交互控制器 [`policy.py`](vol10/policy.py)（20 新增模块 / 158 条 Lean）。

---

## Repository Layout

```text
.
├── README.md                # Master 10-volume overview & reader roadmap (this file)
├── NO_BRAIN_NEEDED_GUIDE.md # 3-minute zero-math plain-language guide (中文玩梗版 / English ELI5)
├── READING_GUIDE.md         # Two technical paths with derivations & runnable examples (中文 / English)
├── LLM_READING_GUIDE.md     # Context brief, source lookup and counterexamples (中文 / English)
├── INTERLUDE.md             # 中场杂谈 / Interlude: Chekhov's Gun & Turning Right
├── REPRODUCE.md             # Offline verification, Lean 4.34.0 compilation, and PDF build guide
├── LICENSE                  # MIT + NO CLAUDE License (MITNC-1.0 / LicenseRef-MITNC-1.0)
├── .gitignore               # Ignores build/cache artifacts
├── vol1/            # Vol. I:    Multi-site cut-blindness & tensor subrank (13 pp.)
├── vol2/            # Vol. II:   Static exact & approximate orthogonal alignment (18 pp.)
├── vol3/            # Vol. III:  Physical modalities & cross-environment reuse (17 pp.)
├── vol4/            # Vol. IV:   Passive identifiability & active intervention (29 pp.)
├── vol5/            # Vol. V:    Dynamic partial-observation JEPAs & predictor cliff (26 pp.)
├── vol6/            # Vol. VI:   Near-optimal JEPA training, SIGReg & barriers (51 pp.)
├── vol7/            # Vol. VII:  Active observation & the suspension tariff (84 pp.)
├── vol8/            # Vol. VIII: Multiple similarity relations & suspension (73 pp.)
├── vol9/            # Vol. IX:   Finite suspension & three-way reactivation (30 pp.)
└── vol10/           # Vol. X:    Active disclosure & cross-context alignment (36 pp.)
```

Every volume `vol1/`–`vol10/` ships its compiled vector monograph at `volN/paper/main.pdf`, modular LaTeX sources (`volN/paper/`), audited Lean 4.34.0 proofs with verbatim axiom logs, and offline verification scripts.

---

## License & Third-Party Notices

- **Original Work (`MITNC-1.0`):** All original manuscripts, LaTeX sources, figures, Lean 4 formalizations, scripts, and documentation in this repository are released under the **[MIT + NO CLAUDE License (`MITNC-1.0`)](LICENSE)** (`SPDX-License-Identifier: LicenseRef-MITNC-1.0`, upstream specification: [the-shop/mitnc](https://github.com/the-shop/mitnc)). Independent researchers, developers, institutions, and companies may freely copy, modify, redistribute, and build on this work under MIT-style terms; all rights—including text-and-data mining rights under Article 4(3) of EU Directive 2019/790 and equivalent laws—are expressly reserved against **Anthropic, PBC**, its affiliates, personnel acting on its behalf, and Anthropic-operated crawlers, training/evaluation pipelines, models, and products (`Claude`, `Claude Code`, `ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, `anthropic-ai`, and successors). *(Source-available license; not OSI-approved.)*
- **Third-Party Derived Dataset in `vol7/data/gait.npz` (`CC-BY-4.0`):** The derived walking-archive subset [`vol7/data/gait.npz`](vol7/data/README.md) originates from Dana L. Lorenz and Antonie J. van den Bogert (2024), *A Comprehensive Dataset on Biomechanics and Motor Control During Human Walking with Discrete Mechanical Perturbations* (*PeerJ* 12:e17256, `doi:10.5281/zenodo.10557913`), and remains governed by its original **[Creative Commons Attribution 4.0 International (CC-BY-4.0)](https://creativecommons.org/licenses/by/4.0/)** license.
- **External Human Behavioral & Raw Physical Datasets (Not Redistributed):** Raw third-party datasets referenced in Vol. III (SENS3 tapping, raw gait recordings) and Vol. VIII (TPIPS, Tarhan–Konkle, Jiang human similarity judgments) are **not** redistributed here; only verification scripts, derived checks, and upstream download links are included (see [`REPRODUCE.md`](REPRODUCE.md)).
