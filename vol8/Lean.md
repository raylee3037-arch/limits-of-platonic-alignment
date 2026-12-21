# Volume VIII · Lean 4 证明索引

要核查“所有独立训练的总体最优解都只差一个固定正交矩阵”，先读 [Audit.lean](proof/Audit.lean) 的 `common_training_test`。它从有限概率律和实际平方预测损失出发。若关心的是**提前保留一位究竟够不够**，直接看 [Before.lean](proof/Before.lean) 与 [Replica.lean](proof/Replica.lean)，再对照 笔记 26 的角度推导。

本库有 **60 个新增模块、341 条新增定理与引理**。另有 [6 个沿用模块](proof/Prior/)，共 39 条。合计 66 个模块、380 条公开的 `theorem` 或 `lemma` 声明。计数包含辅助引理。本文用文件名定位，新声明的完整名称统一以 `Relations.` 开头，例如 `Relations.common_training_test`。旧模块的命名空间为 `Align` 和 `Approx`。

## 一　固定矩阵的三个判据

### 1. 一套白化输出同时接近两个目标

[Targets.lean](proof/Targets.lean) 的 `two_target_frontiers` 对有限维实内积空间中的两个等维子空间构造主标架，给出两个可行性的充要条件。若主角余弦为 $s_j$，最小最坏平方误差分别为

| 可调整的对象 | Lean 中的总误差半径 | 定义与证明 |
|---|---|---|
| 目标各自的正交坐标 | $\sum_j(2-2\sqrt{(1+s_j)/2})$ | [Midpoint.lean](proof/Midpoint.lean) 的 `rotation_radius_iff` |
| 共同子空间投影 | $\sum_j(1-s_j)/2$ | [Plane.lean](proof/Plane.lean) 的 `plane_radius_iff` |

论文按每维报告时再除以 $m>0$。这些半径刻画选一套输出能做到什么。要判定训练目标会不会迫使所有最优解做到，还需要下一项。

### 2. 同一物体跨请求配对的总体训练

[PhysicalGame.lean](proof/PhysicalGame.lean) 中 `Sample` 要求有限支持、每个原子概率为正且总和为一，两套类别各有 $m+1$ 个值且均出现，记录能读出当前类别，保持与切换概率 $a,b$ 都为正且和为一。请求已知，两个请求分别中心化、白化。[Replay.lean](proof/Replay.lean) 的 `loss` 同时计入同类重抽与同物体切换两支，省去不影响最优解的共同因子。

[Agreement.lean](proof/Agreement.lean) 的 `Universal` 要求最优解存在、每个最优解都保持各自请求的目标几何，而且任取两个最优解，都有**同一个**正交矩阵在两个请求上同时适用。允许反射。这里没有给每个请求单独选一次校准。

[Audit.lean](proof/Audit.lean) 把这个要求等价到存在 $r$ 满足 [Solution.lean](proof/Solution.lean) 的 `Strict`。从 [Predict.lean](proof/Predict.lean) 的 `Game` 记两组主标架为 $u,v$，两个方向的条件算子为 $K,L$，对应主角余弦为 $s_j$。三项条件缺一不可。

1. 每列都满足 $Kv_j=s_j u_j$ 与 $Lu_j=s_j v_j$。可在 [ObjectPairs.lean](proof/ObjectPairs.lean) 的 `posterior_clean_iff` 核对单向条件均值等式。
2. 每个 $s_j>0$。
3. 存在非负 $r$，同时控制 $K$ 在 $v^\perp$ 和 $L$ 在 $u^\perp$ 上的算子范数，并满足每列 $br<a+bs_j$。见 [CrossTask.lean](proof/CrossTask.lean) 的 `Ceiling`。

同一判据覆盖恒等预测，以及所有允许全部对角线性预测器的预测器类，包括拟合线性头和任意函数头。实际记录与抽象训练问题的衔接见 [BranchLoss.lean](proof/BranchLoss.lean)、[Nonlinear.lean](proof/Nonlinear.lean) 和 [SameObject.lean](proof/SameObject.lean)。当前类别不可读时为何不可能精确保真，由论文在引入 `Sample` 前论证。

### 3. 两台装置使用不同的正样本律

[Across.lean](proof/Across.lean) 的 `independent_devices` 从两个 `Game`、允许的 `PairLoss` 和坐标矩阵出发。两侧分别通过 `Strict` 后，还须有 $A^\top B=C^\top D$。这正是把各自请求的坐标系放进相同物理类别基后，两个相对变换相等。该文件用左乘作用于列列表。论文用行向量表示输出，转置方向需随之换算。笔记 23 解释物理抽样律如何给出这些块。异构装置最坏误差中单个反射的精确代价由纸笔推导。

## 二　哪些信息要保留，哪些信息能公开

| 问题 | Lean 已核查的范围 |
|---|---|
| 后续答题需要几种私有状态 | [Recovery.lean](proof/Recovery.lean) 的 `later_iff` 以所有未来答案联合区分物体、每个公开符号都可出现为前提，证明精确恢复等价于每个公开符号下的支持大小不超过状态数。 |
| 随机写入是否存在 | [Posterior.lean](proof/Posterior.lean) 的 `posterior_price` 证明写入核与后验分解的双向构造，保留当前可读、线性测试为零与支持大小约束。混合中每个使用的符号有正权重。 |
| 全部条件测试或提前永久写入 | [Full.lean](proof/Full.lean) 的 `full_price`、`persistent_iff` 给出最大类大小与连通分量判据。[Bank.lean](proof/Bank.lean) 的 `bank_iff_pack` 将两侧条件行约束下的随机写入等价到对整个连通分量分配公开符号，每个桶有私有容量上限。 |
| 何时必须获知当前问题 | [Ask.lean](proof/Ask.lean) 的 `exact_ask_budget` 用两张 Gram 表在部分对象上的一致性刻画必须询问的概率。[Cue.lean](proof/Cue.lean) 检查三物体的公开符号与可达状态对计数。[Anonymous.lean](proof/Anonymous.lean) 和 [NoSpare.lean](proof/NoSpare.lean) 核查无显式请求参数的标量代数与可读性步骤。 |
| 两种公开符号是否足够 | [PublicSymbols.lean](proof/PublicSymbols.lean) 的 `two_symbol_frontier` 对 $z>0$、平方余弦下限 $d>1/4$ 的 `binaryChannel` 概率约束证明端点判定，含反向构造。 |
| 一位私有状态能实现多少公开解释度 | [Before.lean](proof/Before.lean) 的 `early_region_iff` 从三种物体的条件写入概率和每个符号至多涉及两种物体出发，精确刻画单位方块内 $x_1+x_2+3x_1x_2\ge1$ 的区域，`early_floor` 给出平均解释度至少 $1/3$。 |
| 两台装置分别选择写法能否降低最坏误差 | [AngleSum.lean](proof/AngleSum.lean) 在驻点等式下证明角度界中的代数步骤。[Replica.lean](proof/Replica.lean) 的 `two_writers` 从 `ReadingPair` 的排序、最大值、均值界和装置间误差约束推出存在同一强度同时通过两项容差。将三种预测头化到这些假设的推导见笔记 26。 |
| 二态随机源覆盖哪些相等解释度 | [SourceSize.lean](proof/SourceSize.lean) 的 `seed_range` 对两个混合口的 `binarySeed` 方程给出精确集合 $\{1/3,\sqrt2-1\}\cup1/2,1)$。$x=1$ 另用确定性写入。随机源结果数、写入熵与私有熵的区别见 [笔记 27。 |

## 三　多端盲区与跨请求标定

- **四端同切口的私有代价。** [Latin.lean](proof/Latin.lean) 的 `cyclic_seven`、`cyclic_attains` 给出四阶循环表均匀三边缘所需的七点下界和达到例。[CyclicBank.lean](proof/CyclicBank.lean) 在模四和为零、两两均匀时证明单原子质量至多 $1/32$ 及支持至少 32。[JointBank.lean](proof/JointBank.lean) 的 `cyclic_separate_requests` 在逐块选择任意一对且其联合测试满足 `JointPairs` 时，给出单原子质量上界 $32^{-n}$。该假设强于仅逐块两两均匀。
- **弱线索与近优解。** [Hint.lean](proof/Hint.lean) 验证线索强度的能量插值。[GateBound.lean](proof/GateBound.lean)、[Stability.lean](proof/Stability.lean)、[Sharp.lean](proof/Sharp.lean) 与 [Cancellation.lean](proof/Cancellation.lean) 在给定算子、矩或分数估计下核查误差不等式。[Collision.lean](proof/Collision.lean) 验证有限频率与原子界的步骤。
- **同谱而标定相反。** [Cycle.lean](proof/Cycle.lean) 和 [PathRigidity.lean](proof/PathRigidity.lean) 处理角度闭环与平面正交标架。[Five.lean](proof/Five.lean) 判断两组五点角度。[Twin.lean](proof/Twin.lean) 的 `training_spectrum` 验证互换两个矩阵块时的特征多项式恒等式。两套实际世界的概率构造及全部切口的对应见 笔记 04 与 笔记 11。
- **精确唯一与近优稳定。** [Calibration.lean](proof/Calibration.lean) 的 `calibration_iff` 针对方向比较的二次损失。[Secants.lean](proof/Secants.lean) 与 [Motion.lean](proof/Motion.lean) 的 `pin_iff` 证明固定参考标架后，正交标架上的边误差平方和有统一的正二次下界，当且仅当精确匹配和斜对称一阶匹配都只能给出共同标架或共同运动。[FourPlanes.lean](proof/FourPlanes.lean) 的 `four_stable_iff` 验证特定四维系统的一阶判别。向所有白化解的误差传递、任意规模最少比较数及图构造见 笔记 25。

## 四　哪些结论要回到论文和独立检查

[Questions.lean](proof/Questions.lean) 验证刺激互不跨组时三选一任务的命名条件和顺序冲突下界，欧氏距离表达到界的构造见论文。人类行为数据、训练拟合与有限矩阵实验属独立证据。

[Exterior.lean](proof/Exterior.lean)、[SignalAxes.lean](proof/SignalAxes.lean) 与 [Scaled.lean](proof/Scaled.lean) 验证模糊当前类别时的若干驻点和外积恒等式。笔记 21 的连续可行域排除还用到 Lean 外部的整数区间证书。完整熵优化、四端价格表其他格、傅里叶展开、渐近率与最少比较数的一般构造依靠论文证明。复现入口见 [REPRODUCE.md](REPRODUCE.md)。

## 五　如何运行

在 `vol8/` 目录执行。建议用 Python 3.10 或更高版本，需准备 Lean 4.34.0、预编译的 mathlib 及其依赖。脚本核对 mathlib 的 Git 提交 `5ed2965256430c3649e86755f9576b54eca72435`，并从每个依赖的 `.lake/build/lib/lean` 加载库。使用 elan 时，根目录的 Lean 工具链决定编译器。

默认先找项目内的 `.lake/packages`，请将环境变量 `MATHLIB_PACKAGES` 设为包含 `mathlib` 和其他依赖子目录的 packages 目录。脚本不下载依赖。

```powershell
# 快速复核提前写入、二态源和跨装置不等式，连同依赖共 4 个模块
python -B check_lean.py SourceSize Replica

# 全量重编并写出根目录报告
python -B check_lean.py

# 开发时按源码、依赖与缓存状态复用已有检查
python -B check_lean.py --resume
```

[check_lean.py](check_lean.py) 使用 `-j2` 和 `-DwarningAsError=true`，按依赖顺序执行，并逐条核对 `#print axioms`。允许的公理只有 `propext`、`Classical.choice`、`Quot.sound`。选择模块时填文件主名，不带路径。指定 `Audit` 会引入全部 66 个模块，但指定任何目标都不覆盖 [根目录报告](lean-verification.txt)。无目标运行成功才更新报告。

中间文件在 `work/lean/`，失败时优先看对应的 `.err` 和终端输出。脚本的单模块限时 180 秒，整轮限时 1,800 秒。超时说明检查没跑完。
