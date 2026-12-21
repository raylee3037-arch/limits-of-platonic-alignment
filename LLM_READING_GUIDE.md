# LLM 阅读与续推指南 · Reading and extending Limits of Platonic Alignment

[中文开局](#中文开局) · [选原文](#按问题取原文) · [续推](#从哪一行接着推) · [自测](#用反例自测)  
[English start](#english-start) · [Find sources](#find-the-relevant-source) · [Derive](#where-to-resume-the-derivation) · [Self-test](#test-with-counterexamples)  
[Human guide](READING_GUIDE.md) · [Series](README.md) · [Evidence and reproduction](REPRODUCE.md)

## 中文开局

给没有聊天记录的模型。只需要一个问题、下面的短说明和索引中与该问题匹配的原文。仓库包含论文、可执行例子和部分结论的 Lean 证明。**本文件面向阅读论文的模型。研究语言模型本身的入口在[这里](#语言模型的第一步)。**

### 可复制的短说明

> 我在读[《柏拉图对齐的边界》十卷](https://github.com/raylee3037-arch/limits-of-platonic-alignment)。请检验以下命题（填入改动与待证结论）。
>
> 先定义同一行代表的事件、各端实际可见的历史、训练配对或预测律、预测头、白化与误差单位。区别给定输出、存在合适读出、所有总体最优解、所有近优序列、实际优化轨迹。主动协议先固定一套因果策略。精确最优解族应非空。对每组独立选择的模型，每端只能选一次正交矩阵，跨全部匹配事件复用。若目标预先指定，另检验忠实性。
>
> 从所附章节或仓库里找原文，给出卷、节、命题名或源码标签。只带入满足条件的结论。指出改动后第一处不再成立的推导，给出可检查的推导、最小反例或仍缺的条件。把论文结论、自己的推论、数值证据、猜想分开。若只有摘要，明确还要读取哪段原文才能核实。

**约定。** JEPA 在表征空间预测正样本对的另一端。悬置指当前训练器看不到、控制器却为未来保留的区别。公开记录包括训练器能观察到的选择、缺席与时间。条件化测量可以换，跨模型校准矩阵固定。

**共同记号。** $F_i(e)$ 是事件 $e$ 上第 $i$ 端输出的行向量，宽度 $m$。$\mathcal F_i(\pi)$ 是固定策略 $\pi$ 下所有总体最优解的部署输出族。这里 $\pi$ 表示策略，在卷 V 中它也可表示正样本表。比较前把问题、时刻、对象、环境、传感器随机量放进共同事件索引，明确哪些量仅供评测。主动精确命题的一种形式为

$$
\begin{gathered}
\exists \pi\in\mathcal P_b,\quad \forall (F_i)_i\in\prod_i\mathcal F_i(\pi),\\
\exists (Q_i)_i\in O(m)^k,\quad \forall e,i,j,\\
F_i(e)Q_i=F_j(e)Q_j .
\end{gathered}
$$

$k\ge2$ 端，$\mathcal P_b$ 已含预算、时序和未来服务要求。固定观测时去掉最外层搜索。允许反射，矩阵可随所选模型组改变。事件内不得另选旋转、平移、缩放、重排或白化。若论文允许分组白化，记录它发生在何处。给定目标 $H$ 时逐端要求 $F_iQ_i=H$。检验单个训练结果时去掉全体最优解量词。

## 按问题取原文

先打开一行。链接指向相对仓库根目录的 LaTeX 源文件，节号按 `volN/paper/main.tex` 的引入顺序。标签用于在源码中定位证明。若需图表，打开同卷 `paper/main.pdf`。

| 问题 | 先读 | 关键分歧 |
| --- | --- | --- |
| 同谱能否判定共享 | [I §1](vol1/paper/sections/01_intro.tex)、[§7](vol1/paper/sections/07_scope_formal.tex) | 系数张量的局部有符号线性合成，平方条目才给该处的概率表 |
| 看得见与能对齐 | [II §2](vol2/paper/sections/02_exact_criteria.tex) `prop:gram`、[§4](vol2/paper/sections/04_approx_criteria.tex) | 给定输出、固定目标、自由白化读出是三个优化域 |
| 跨人、跨时复用 | [III §4](vol3/paper/sections/04_reuse_theory.tex)、[§3 实测](vol3/paper/sections/03_gait.tex) | 固定读出与逐环境校准的权限，模板控制、特征表和人群划分 |
| 有限记录与主动判定 | [IV §2](vol4/paper/sections/02_passive_decision.tex) `prop:logical-id`、[§5](vol4/paper/sections/05_active_control.tex) | 判定每个兼容世界都有解，与交付一套共同可用配方 |
| 所有最优解、固定误差 | [V §1](vol5/paper/sections/01_problem.tex) `th:main`、[§2](vol5/paper/sections/02_identity.tex) `th:spectrum`、[§4](vol5/paper/sections/04_joint.tex) | 截断并列在部署行是否可见，多端多组要同时满足 |
| 预测头变动、近优极限 | [V §6](vol5/paper/sections/06_learned.tex) `th:prune`、`th:slack`，[VI §2](vol6/paper/sections/response.tex) `th:main` | 精确可达性、近优输出有界性、极限唯一性与[优化轨迹](vol6/paper/sections/optimization.tex) |
| 要保留什么，交付什么 | [VII §2](vol7/paper/sections/flow.tex) `thm:face`、[§22](vol7/paper/sections/redraw.tex) | 行为可区分、压缩预测算子、装置时钟 |
| 换题后仍用一个矩阵 | [VIII §1](vol8/paper/sections/setting.tex)、[§6](vol8/paper/sections/three.tex)、[§11](vol8/paper/sections/geometry.tex) | 题内排序、题间坐标和未来回答 |
| 存储率与再激活容量 | [IX §2](vol9/paper/sections/history.tex) `th:history`、[§3](vol9/paper/sections/channels.tex) `th:joint`、[§7](vol9/paper/sections/scope.tex) | 公开历史、三腿分离读出与自由联合解码 |
| 主动披露与共同失真 | [X §1](vol10/paper/sections/experiment.tex)、[§2](vol10/paper/sections/rotation.tex) `th:rates`、[§3](vol10/paper/sections/control.tex) | 同率可共同偏离，异率结论依赖规定耦合与观察接口 |

## 从哪一行接着推

**A　如果改动只在评测端。** 固定同宽输出，先比较 $K_F(e,e')=F(e)F(e')^\top$。相等则对应行的线性组合等长，行空间等距可延拓为正交矩阵。全部独立最优解对齐要求各端 Gram 族的并集为单点，锚定时该点还要等于 $HH^\top$。同一端两个解可借另一端同一个解比较。单独题内块会丢掉题间块，$F^\top F$ 会丢掉事件索引。正容差时先确定是每坐标均方、总均方、均方根还是最坏方向。每组分别最小化再取最大值通常只给共同矩阵的下界。

**B　如果改了训练律。** 先算目标 $h$ 在可见历史上的投影 $\mathbb E[h\mid x]$，再写损失。卷 V §2 的有限恒等头使用对称化联合表 $J$、边缘对角阵 $D$ 和去常数的 $T=D^{-1/2}JD^{-1/2}$。保留全部最优投影 $P$，用历史选择矩阵 $\Pi$ 回到事件 $K=\Pi D^{-1/2}P D^{-1/2}\Pi^\top$。新预测头先做条件方差分解，核对相同头输入是否要求相同条件均值。软惩罚改查 [V §9](vol5/paper/sections/09_soft_covariance.tex)。更换停止梯度、编码器共享或头的侧信息后，重新求可达集合。

**C　如果改了历史或服务时间。** 列出写入、删除、题号到达、探测、回复和入日志的顺序。每个接收端按实际可见记录合并分支，包括可见等待和缺席。未来同一后缀要求不同答案的过去不能合并。单切口、统一后缀域、精确服务、自由解码时，峰值是每个公开格内不同答案向量数的最大值。多时刻要证明状态更新可实现。训练端另查 VII §2 的可读性、压缩后不变性和严格谱优势。该三头共同判据要求自伴半正定算子与该节的白化约束。

**D　如果比较 IX 和 X。** 区分私有峰值 $\log_2 b$、平均条件熵 $H_2(S\mid Y)$ 和公开库大小。IX §2 用固定三列、固定允许的正切换率、正的总误差容差及精确未来恢复。旧答案透露随机两坐标并以概率 $\theta$ 增加第三个时，两个指定世界的渐近差是 $\theta$ 比特/件。整批增长宽度见 [IX §1](vol9/paper/sections/protocol.tex)。三阶通道另需声明正交性、增益、串扰和解码限制。卷 I 的子秩不能直接代入。ATG 的指数和 SAC 的条件计价只在原文接口下使用。

X §2 中 $p,q$ 是训练换题率。四个标签各有四值，宽度 3，分题硬白化。记录在抽取有向边之前固定。每个可见格内六张两标签表都均匀，等价于文中的 $\Xi=0$。同信息、同类预测头、规定的配对与物理耦合、不同的 $p,q\in(0,1/64]$ 才用该节的双边界。异构接口与混合头另读[附录 B](vol10/paper/sections/rates.tex)。[§7](vol10/paper/sections/choice.tex)的晚到问题与[§9](vol10/paper/sections/receivers.tex)的接收端分离改变的是权限。不要把无标注的通用模型比较当成这个有限实验。

### 语言模型的第一步

写出要比较的层、读数位置、同一批前缀、词表对应与输出头。若无偏置且两个线性头可分别调整，相同预测允许 $(H,W)\mapsto(HA,A^{-1}W)$。先用相对参考词的对数几率矩阵 $L=H\Delta W$ 消掉逐行常数。同宽且 $\operatorname{rank} L=m$，列空间才由这一论证锁定。再有同一评测权重下的单位二阶矩，才能把所得可逆关系收紧为正交关系。先尝试删去最后一行头权重的词间差异，检查哪一维变得不可见。见[教学推演和前提](READING_GUIDE.md#怎样把问题带到语言模型)。

## 用反例自测

| 需要拒绝的跳步 | 最小检查 |
| --- | --- |
| 各题内积都对，所以能一起对齐 | 两题各取非零块 $u$，比较 $(u,u)$ 与 $(u,-u)$，跨块符号相反 |
| 精确全对，所以近优也稳定 | [V 的四状态表](vol5/lean/examples/learned.json)配合 [compare.py](vol5/lean/examples/compare.py) 输出精确为真、所有趋优序列对齐为假 |
| 两个模型一致，所以用了正确物理信息 | [VII §22](vol7/paper/sections/redraw.tex)允许只靠时钟，[X §2](vol10/paper/sections/rotation.tex)允许同率下共同偏离 |
| 每个时刻的记录单独无害，所以日志无害 | 独立公平位 $K,R$，先发 $K$，再发 $K\oplus R$。各条与 $R$ 独立，整段能恢复 $R$ |
| Lean 有同名定理，所以整段物理结论已形式化 | [V 的 `Platonic.phase_value`](vol5/lean/proof/Phase.lean)证明约束盒中的标量极值。由历史律得到该极值问题还需[V §5](vol5/paper/sections/05_phase.tex)的推导 |

**一次合格的续推示例。** 把[卷 V §5](vol5/paper/sections/05_phase.tex)的固定正重抽率改为 $\rho_n=1/n$，训练超额预算也取 $\eta_n=1/n$，第一端始终最优。每个 $n$ 都有唯一的最优平面。代入该节 $t=\min(2,\eta_n/\rho_n)=1$，最坏合并误差始终为 1。原来固定问题的近优极限没有给出跨问题的一致保证。对这组相位实验且 $\rho_n>0$，要让最坏误差趋零，恰需 $\eta_n/\rho_n\to0$。这是代入公开公式的推论。

**核对符号。** [卷 V 形式化说明](vol5/paper/sections/10_verification_bridge.tex)记载 Lean 使用列向量和坐标求和误差，每坐标预算需乘 $m$。在[卷 X 的形式化说明](vol10/Lean.md)里，`late_question_price` 的 $p,q$ 是两个问题各自的条件早答率，和训练换题率不同。`ent` 用自然对数，比特需按 $\ln 2$ 换算。

**回答时保留四项。** 结论与量词，原文定位与所用假设，新增计算或反例，仍需成立的条件或下一项可区分的检验。数值结果写清对象和单位，证明引用给出具体声明。缺少原始观测时，只报告可从已有材料判定的部分。

---

## English start

This file is for a model with no prior chat. Supply one question, the brief below and the matching source sections. The [language-model exercise](#first-step-for-language-models) concerns language models as objects of study.

### A brief to copy

> I am reading [Limits of Platonic Alignment](https://github.com/raylee3037-arch/limits-of-platonic-alignment). Test the following change and proposed claim (insert both here).
>
> Specify the matched event, what each learner can observe, training pair or prediction law, predictor inputs, normalization and error units. Distinguish given fits, existence of a readout, every population optimum, every vanishing-excess sequence and actual optimization. For active acquisition fix a causal policy before training. Require nonempty optimum sets for exact claims. For each independent tuple of fits allow one orthogonal map per learner, shared across every matched event. Check faithfulness separately if a target is given.
>
> Locate the source by volume, section and theorem name or TeX label. Apply only results whose premises hold. Identify the first affected step, then supply a checkable derivation, a minimal counterexample or the precise missing condition. Separate source results, your deductions, numerical evidence and conjectures. If only a summary is available, identify the primary text needed to verify the claim.

**Conventions.** A joint-embedding predictive architecture (JEPA) predicts the other endpoint of a positive pair in representation space. Suspension retains a distinction for future use while withholding it from current training. Public records include observable choices, absences and timing. A measurement may depend on the request while cross-model calibration stays fixed.

**Notation.** $F_i(e)$ is an output row of width $m$ at event $e$. Let $\mathcal F_i(\pi)$ be the deployment output family of population minimizers under policy $\pi$. Volume V also uses $\pi$ for a positive-pair law. Align the event indices, including time, object, request, environment and device randomness. Mark evaluator-only fields. One exact active question is

$$
\begin{gathered}
\exists \pi\in\mathcal P_b,\quad \forall (F_i)_i\in\prod_i\mathcal F_i(\pi),\\
\exists (Q_i)_i\in O(m)^k,\quad \forall e,i,j,\\
F_i(e)Q_i=F_j(e)Q_j .
\end{gathered}
$$

There are $k\ge2$ learners. $\mathcal P_b$ includes capacity, chronology and future service requirements. Drop the outer search when observations are fixed. Reflections are allowed. New fits may require new maps. During evaluation keep scale, row order, origin and whitening fixed. If a paper allows grouped whitening, locate it in the protocol. For an anchor require $F_iQ_i=H$ for the specified $H$. For a particular tuple drop the quantifier over all solutions.

## Find the relevant source

Open one row first. Links point to the repository's LaTeX sources. Follow the input order in `volN/paper/main.tex`. Use source labels within the stated volume. Figures and tables are in `volN/paper/main.pdf`.

| Question | Start here | Distinction to preserve |
| --- | --- | --- |
| Equal spectra and sharing | [I §1](vol1/paper/sections/01_intro.tex), [§7](vol1/paper/sections/07_scope_formal.tex) | Signed local linear synthesis on coefficients vs the law of normalized squared entries |
| Readability and alignment | [II §2](vol2/paper/sections/02_exact_criteria.tex) `prop:gram`, [§4](vol2/paper/sections/04_approx_criteria.tex) | Fixed outputs, a specified target and free whitened encoders |
| Cross-environment reuse | [III §4](vol3/paper/sections/04_reuse_theory.tex), [§3 data](vol3/paper/sections/03_gait.tex) | Shared readout, permitted local calibration, templates, feature class and split |
| Identifiability and intervention | [IV §2](vol4/paper/sections/02_passive_decision.tex) `prop:logical-id`, [§5](vol4/paper/sections/05_active_control.tex) | Every compatible world has a solution vs one recipe works in all |
| Every optimum, simultaneous error | [V §1](vol5/paper/sections/01_problem.tex) `th:main`, [§2](vol5/paper/sections/02_identity.tex) `th:spectrum`, [§4](vol5/paper/sections/04_joint.tex) | Cutoff freedom visible at deployment and one choice for every pair and group |
| Learned head, near-optimal limit | [V §6](vol5/paper/sections/06_learned.tex) `th:prune`, `th:slack`, [VI §2](vol6/paper/sections/response.tex) `th:main` | Attainment, boundedness, common limiting kernel and [actual training](vol6/paper/sections/optimization.tex) |
| Retention and release | [VII §2](vol7/paper/sections/flow.tex) `thm:face`, [§22](vol7/paper/sections/redraw.tex) | Distinguishable futures, compressed operator and device clock |
| Cross-question calibration | [VIII §1](vol8/paper/sections/setting.tex), [§6](vol8/paper/sections/three.tex), [§11](vol8/paper/sections/geometry.tex) | Local orders, relative coordinates and future answers |
| Memory and reactivation | [IX §2](vol9/paper/sections/history.tex) `th:history`, [§3](vol9/paper/sections/channels.tex) `th:joint`, [§7](vol9/paper/sections/scope.tex) | Visible history, three separate readings and free joint decoding |
| Active disclosure and shared error | [X §1](vol10/paper/sections/experiment.tex), [§2](vol10/paper/sections/rotation.tex) `th:rates`, [§3](vol10/paper/sections/control.tex) | Equal rates can hide shared distortion. Distinct rates need the specified coupling |

## Where to resume the derivation

**A. Evaluation changed.** Compare $K_F(e,e')=F(e)F(e')^\top$ for given equal-width outputs. Equality induces an isometry of row spans and hence an orthogonal extension. For every independent optimum to align, the union of the Gram families must be a singleton. For a fixed anchor it must be $HH^\top$. Compare two optima at one end via a fixed optimum at another. Within-question blocks lose cross-question entries. $F^\top F$ loses event labels. At positive tolerance specify per-coordinate mean square, total square, root mean square or worst direction. Minimizing separately in each group before taking the maximum generally gives only a lower bound for a common map.

**B. Training changed.** Project the target onto observations via $\mathbb E[h\mid x]$, then write the loss. For V §2 use symmetrized pair mass $J$, marginal diagonal $D$ and centred $T=D^{-1/2}JD^{-1/2}$. Keep every optimal projector $P$. Pull back by the history selector $\Pi$ to get $K=\Pi D^{-1/2}P D^{-1/2}\Pi^\top$. For a learned head, decompose conditional variance and check whether identical head inputs require identical means. For soft penalties consult [V §9](vol5/paper/sections/09_soft_covariance.tex). Recompute feasible outputs if stop-gradient, encoder tying or predictor side information changes.

**C. History or service changed.** Order the write, deletion, request, probe, reply and logging events. Merge branches by each receiver's visible record, including visible waits and absences. Pasts requiring different answers under a common suffix must remain distinguishable. With one cut, common suffix domain, exact service and free decoding, take the maximum number of distinct response vectors in a public cell. For many cuts also prove implementable updates. Independently check readability, invariance after compression and strict separation in VII §2. Its common three-head test assumes a self-adjoint positive semidefinite operator and the stated whitening.

**D. Comparing IX and X.** Separate peak private bits $\log_2 b$, average $H_2(S\mid Y)$ and public alphabet size. IX §2 fixes three columns, an admissible positive switching rate, positive aggregate tolerance and exact future recovery. Disclosing two random coordinates and a third with probability $\theta$ gives a gap of $\theta$ bits per item for the specified worlds. Growing batch width belongs to [IX §1](vol9/paper/sections/protocol.tex). For three-way channels state orthonormality, gain, cross-talk and decoder constraints before using a subrank bound. Keep ATG exponents and SAC prices within the interfaces defined in the papers.

In X §2, $p,q$ are training switch probabilities. Four labels each have four values. Use width three and hard whitening by request. Fix the visible history before drawing the directed edge. All six conditional pair tables uniform within each positive-mass cell is the test $\Xi=0$. Use the two-sided bound for the same information, same head class, specified positive pairs and physical coupling, and distinct $p,q\in(0,1/64]$. Check [Appendix B](vol10/paper/sections/rates.tex) for unlike histories and mixed heads. The [late request](vol10/paper/sections/choice.tex) and [split receivers](vol10/paper/sections/receivers.tex) change information rights. Arbitrary unlabelled model comparisons do not implement this experiment.

### First step for language models

Name the layer, position, matched prefixes, vocabulary correspondence and head. For a bias-free interface with freely adjustable linear heads, equal predictions permit $(H,W)\mapsto(HA,A^{-1}W)$. Remove softmax row constants with log odds against a reference token, $L=H\Delta W$. At common width $m$, full rank $\operatorname{rank}L=m$ identifies the column space by this argument. A common identity second moment under shared weights then forces the resulting invertible map to be orthogonal. Set the last row of $\Delta W$ to zero and check which direction becomes invisible. See the [worked exercise and its hypotheses](READING_GUIDE.md#taking-the-question-to-language-models).

## Test with counterexamples

| Shortcut to challenge | Minimal check |
| --- | --- |
| All local Grams match, so calibration carries across questions | With nonzero block $u$, compare $(u,u)$ and $(u,-u)$. Cross blocks change sign |
| Every exact optimum aligns, hence near-optima are stable | [V's four-state table](vol5/lean/examples/learned.json) with [compare.py](vol5/lean/examples/compare.py) gives true for exact agreement and false for every vanishing-excess sequence aligning |
| Agreement identifies the intended variable | [VII §22](vol7/paper/sections/redraw.tex) permits the clock alone. [X §2](vol10/paper/sections/rotation.tex) permits common distortion at equal rates |
| Each release is harmless in isolation, hence so is the log | Take independent fair bits $K,R$. Publish $K$ and later $K\oplus R$. Each alone is independent of $R$, together they recover it |
| A Lean theorem name certifies the whole physical argument | [`Platonic.phase_value`](vol5/lean/proof/Phase.lean) proves a scalar maximum on a constrained box. [V §5](vol5/paper/sections/05_phase.tex) derives that problem from the history law |

**Example of a valid extension.** In [V §5](vol5/paper/sections/05_phase.tex) replace the fixed positive redraw probability with $\rho_n=1/n$. Give the second learner excess budget $\eta_n=1/n$, keeping the first optimal. Each problem has a unique optimal plane. Yet $t=\min(2,\eta_n/\rho_n)=1$ gives worst pooled error 1 for all $n$. Fixed-problem stability supplies no uniform guarantee over this family. For these phase experiments with $\rho_n>0$, the worst error vanishes exactly when $\eta_n/\rho_n\to0$. This is a deduction from the published formula.

**Check conventions.** [V’s ledger](vol5/paper/sections/10_verification_bridge.tex) uses columns and summed coordinate costs in Lean. Multiply a per-coordinate budget by $m$. In [X’s formal scope](vol10/Lean.md), $p,q$ in `late_question_price` are conditional early-reply probabilities for the two questions. They differ in meaning from the training rates. `ent` uses natural logs, so divide by $\ln 2$ to obtain bits.

**Return four things.** The claim with quantifiers, a source locator with applicable hypotheses, a new calculation or counterexample, and the remaining condition or discriminating test. Give units for numbers and exact declarations for formal claims. When records are missing, state what the available evidence can resolve.
