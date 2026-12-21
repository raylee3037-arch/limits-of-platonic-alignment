# Volume VI · Lean 4 证明导读

[卷六总入口](../../README.md) · [卷六英文专著与尾声 PDF](../../paper/main.pdf) · [主文核验](../lean-verification.txt) · [续注核验](../mask-verification.txt)

含尾声的主文共 35 个模块、248 条定理和引理，其中新写 226 条。续注另有 2 个模块 27 条。合计 37 个模块、275 条，其中 253 条新增。下面区分直接形式化的陈述与需要结合论文阅读的部分。

## 尾声 · 推论 24

[Volume VI Epilogue (pp. 49–51)](../../paper/main.pdf) 对应以下三个文件，共 28 条新声明。在 `vol6/lean/` 目录用 `python -B check_lean.py --resume RotationBudget` 可只核验这三份文件。全部定理都在 `Stable` 命名空间。

1. [AdamStep.lean](AdamStep.lean) 的 `adam_corrected_bound` 和 `adam_direction_bound` 从零矩初值与任意实梯度序列出发。衰减系数固定为 0.9 和 0.999，根号外的稳定项严格为正，无权重衰减。从首次更新起，偏差修正后单坐标步幅不超过 $7.3\alpha_t$。
2. [RemainingRate.lean](RemainingRate.lean) 的 `rate_prefix_exclusion` 处理有限步。`remaining_rate_margin` 与 `remaining_rate_no_hit` 用 `Summable` 明确要求未来学习率可求和，给出统一距离下界和无限期排除。发散时不能把 Lean 的实数无穷和默认值当作剩余预算。
3. [RotationBudget.lean](RotationBudget.lean) 中 `encoder_block_rms` 和 `adam_encoder_step` 核对 36 个坐标的四块均方根度量。`adam_encoder_distance` 即式 (46)（推论 24），`adam_encoder_no_hit` 是一般目标集的不可达结论。`adam_orbit_prefix`、`adam_orbit_tail` 和 `adam_fixed_window` 给出 0.05052 和 25,260 步的数值实例。

`adam_loss_prefix`、`adam_loss_tail` 接受 $H\le0.001\Rightarrow D\le4H$ 这一显式前提。它来自 [Volume VI §10 与 Epilogue](../../paper/main.pdf)。$0.98443\le q\le0.98444$ 与起点 $D\ge0.5$ 也都是实例前提，分别见高斯方差引理和伴随实验归档中的 `results/mask_inertia.csv`。对应的浮点训练过程没有在 Lean 中执行。

## 先读四条

- [Arbitrary.lean](Arbitrary.lean) 中的 `Stable.architecture_iff` 给出有限事件的全称近优判据。每端 `Study` 记录实际可达的“超额和部署表”集合，要求超额非负且能任意逼近零。既不假设参数空间紧，也不要求达到下确界。存在某个正容差内的有界性来自结论的一侧。
- [Differential.lean](Differential.lean) 中的 `Stable.derivative_iff` 把它改写成扰动最优值的共同双侧导数，使用 mathlib 的 `HasDerivAt`。输入端至少两个，事件集与端集有限，坐标宽度相同。独立重训可以复制同一端。`Rotation` 指实欧氏空间上的线性等距同构，包含反射。
- [OpenTraining.lean](OpenTraining.lean) 中的 `Stable.open_training` 证明一组初值的开邻域内，四状态归一化训练超额趋零，固定符号对齐平方误差趋于 2，增益趋于正无穷。参数为四个实数，固定 ReLU 特征，步长按当前增益调整。
- [Masking.lean](../followup/Masking.lean) 中的 `Stable.mask_ratio_iff` 在给定下界、距离控制和任意小正代价下的可达性时，推导全部合格解稳定的精度条件。何时高斯双帧模型提供这些前提，见 [Volume VI §10](../../paper/main.pdf)。

## 证明链

| 环节 | 模块 | 核验的内容 |
|---|---|---|
| 前作 | [Rigid](Prior/Rigid.lean) · [Orbits](Prior/Orbits.lean) · [Joint](Prior/Joint.lean) · [Horizon](Prior/Horizon.lean) | 第二卷与第五卷的等距延拓、独立选解、共同分块内积和有限检测。依赖已随包提供 |
| 从近优极限到固定轨道 | [Closure](Closure.lean) · [StableOrbit](StableOrbit.lean) · [AllNear](AllNear.lean) · [Arbitrary](Arbitrary.lean) | 紧闭包上零集判据、正交轨道、独立联合配准、统一参考表、有界性及一般架构判据 |
| 从风险值到几何 | [Response](Response.lean) · [Probes](Probes.lean) · [LossOnly](LossOnly.lean) · [Differential](Differential.lean) | 有界标量扰动、下确界、正尺度、全部归一化内积、导数形式 |
| 线性块和部署 | [Readout](Readout.lean) · [RankDrop](RankDrop.lean) · [Transfer](Transfer.lean) | 投影消元、仿射降秩例、核包含、中心和相对增益的充要条件。最后一条要求偏差变量满足指定线性与二次形式 |
| 正容差下的两解直径 | [Principal](Principal.lean) · [PairSharp](PairSharp.lean) | 主坐标下的双随机重排、预算两向证明 `pair_iff_budget`、镜像构造、贪心最优性和第一主角代价 |
| 四状态 | [Four](Four.lean) · [Escape](Escape.lean) · [Law](Law.lean) · [Gradient](Gradient.lean) | 直接从 16 项加权误差导出超额、仿射界、差分判据、分段头表达式、梯度 |
| 自适应步长梯度下降 | [BasinBounds](BasinBounds.lean) · [BasinStep](BasinStep.lean) · [BasinMove](BasinMove.lean) · [BasinCost](BasinCost.lean) · [Training](Training.lean) · [OpenTraining](OpenTraining.lean) | 变量代换、单步不变性、增长界、有限步误差、实际递推与三个极限、开集 |
| 软正则、分组与训练分布 | [Soft](Soft.lean) · [Grouped](Grouped.lean) · [Scatter](Scatter.lean) | 特征函数误差代数、八状态确定性条件与插值、独立配对的均值和方差分解 |
| 独立连续样本 | [Gaussian](Gaussian.lean) · [History](History.lean) | 高斯方差混合的严格支撑不等式、符号平均误差、极限矩阵方程、投影分类和反向构造 |
| 系列尾声 | [AdamStep](AdamStep.lean) · [RemainingRate](RemainingRate.lean) · [RotationBudget](RotationBudget.lean) | 矩递推、任意轨迹的位移界、共同轨道和损失门槛的不可达条件 |
| 遮帧续注 | [Masking](../followup/Masking.lean) · [Barrier](../followup/Barrier.lean) | 分段线性映射、点态密度与方差下界、标量预算、投影误差与谱隙、步幅下界、有限容差常数 |

Lean 的有限表使用最大行范数。有限正权的 Frobenius 范数与它给出相同的收敛命题。主文中的显式范数常数按文中定义。下面这些步骤由文稿推导或其他程序核验。

- 由奇异值分解选取主坐标、稠密插值、随机方向概率一检测、可分 $L^2$ 的尾部条件、正则积分和紧性、从高斯模型过渡到矩阵极限，都有纸面论证。
- 续注从矩阵范数、条件密度、四阶球面矩推到标量前提的部分，以及连续路径的特征值论证，见 [Volume VI §10](../../paper/main.pdf)。定向舍入和正定性检验使用 Python。
- 训练频数来自实际执行。四参数轨迹定理只验证文中的确定性递推。全隐层 AdamW 的随机轨迹和实测步态表另行复核。

## 复编译

在 `vol6/lean/` 目录（本目录不含 `lakefile.toml`，请先在外部准备 Lean 4.34.0 + mathlib `5ed2965256430c3649e86755f9576b54eca72435` 的 Lake 工作区）并将 `MATHLIB_PACKAGES` 指向已构建的 Lake 包父目录，内含 `mathlib/.lake/build/lib/lean` 和依赖包。例如在作者本机可使用：

```powershell
$env:MATHLIB_PACKAGES = '<path-to-mathlib-packages>'
python -B check_lean.py
python -B check_lean.py --mask
```

命令按依赖顺序在 `work/lean` 生成临时编译单元，开启 `-j2 -DwarningAsError=true`。逐声明检查 `#print axioms`。允许的标准依赖仅有 `propext`、`Classical.choice`、`Quot.sound`。两条命令分别生成主文和续注报告。完整编译不复用本项目的既有编译产物，依赖库使用已构建版本。

开发时可用 `python -B check_lean.py --resume Differential` 或 `python -B check_lean.py --mask --resume Barrier`。恢复会匹配源文、工具链、编译选项和依赖时间。交付的主文记录合并了原先一次编译的 30 个模块、后续两份高斯历史证明及尾声的 3 个模块，按依赖和源码一致性核对。续注两模块也分别编译并核对。完整核验清单见 [lean-verification.txt](../lean-verification.txt) 与 [mask-verification.txt](../mask-verification.txt)。
