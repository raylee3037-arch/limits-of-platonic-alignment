# Volume IV (Part II: Active Observation) · Lean 4 形式化覆盖与复建

[卷四英文专著](../../../paper/main.pdf) · [核验输出](../lean-verification.txt) · [构建器](../check_lean.py) · [卷四导读](../../../README.md)

**本地逐文件重建通过 19 个文件的 102 条定理。** 本部分新增 15 个文件、79 条定理，命名空间 ActiveID。复用 Part I（`passive/`）的 4 个文件、23 条定理，命名空间 PhysicalID。按文件统计首列以 `theorem` 声明的命题。每个命题都有 `#print axioms` 输出，允许列表为 propext、Classical.choice、Quot.sound。构建器不接收实验数据。下表写明证明对象及其条件。

## 实际核验覆盖范围

| 文件 | 数量 | 关键命题和范围 |
|---|---:|---|
| [Control](Control.lean) | 4 | tree_iff 对任意状态、动作和反馈类型证明状态集合递推等价于一棵可执行的树。persistent_pair 给不可分反例。goal_readable 给记录纤维判据。原始部署标签由状态携带，使用时要求转移保持标签。 |
| [Minimax](Minimax.lean) | 4 | policy_minimax 用有限维分离证明随机行对任意列集的阈值对偶。votes 与 best_vote 化到整份记录的一范数。 |
| [Reset](Reset.lean) | 3 | 在 Part I（`passive/`）的独立重复定理上构造动作和结果的联合观测，证明均匀记录仍有正间隔的等价。 |
| [Adaptive](Adaptive.lean) | 6 | Attain 由提前回答、有限随机混合、按响应继续三种规则生成。adaptive_overlap 给出剩余共同质量的幂下界。implement_logged 嵌入预排随机试验。adaptive_iff 对任意世界集和有限动作、结果给充要条件。 |
| [Two](Two.lean) | 4 | 二维共正的闭式判据、齐次化、正尺度不变性，从真实希尔伯特响应的凸包得到两工况矩阵条件。 |
| [Coverage](Coverage.lean) | 7 | 同盲区端点能否相容，b=2γ 的取等边界，确定性误差预算，非负加权积分的下确界夹逼，任意有限工况的共正与正对角合同，逐项扰动界。 |
| [Deployment](Deployment.lean) | 3 | 展开希尔伯特组合平方范数。measured_deployment 从 Part I（`passive/`）的 ApparatusFits 直接推出有解与实测矩阵共正的等价。假设投影恒等式、等距嵌入、正阈值以及正对角缩放的观测方程。 |
| [Cases](Cases.lean) | 8 | 四个删除条目的判断由精确实数和根号证明。两组末端门的混合公式，以及交换两行的乘积增益。四个矩阵由响应律实现，另由正文和枚举核对。 |
| [Signature](Signature.lean) | 5 | signature_iff 证明任意度量空间中的紧像判据。Emulate 要求能一致逼近统计量的连续判别函数，Obscure 要求共享统计量时存在接受率任意接近的相反世界。另有有限耦合推出坏对的引理。 |
| [Matching](Matching.lean) | 6 | threshold_kernel、threshold_ray、scalar_forced 证明单个对称双线性观测识别门槛时，内点边界和邻近弧条件迫使标量性。另证标量充分性、部分匹配和等二阶矩下的配对损失恒等式。 |
| [Refresh](Refresh.lean) | 12 | residual_overlap 处理两侧故障，pulse_iff 把有限支撑相反矩能否相同归结为对偶权重。one_pulse_iff、two_pulses 在给定区间上给出一次幂与两次脉冲的条件，quadratic_distance 与 pulse_hard_pair 核对数值下界用的间隔。 |
| [Address](Address.lean) | 4 | k 个二元回答和 L 个内部状态对命中地址数的双重限制，零错误容量下界，未命中的两类风险与有限种子的平均下界。 |
| [Entropy](Entropy.lean) | 6 | 用二元熵凹性证明弦下界，refinement_min 对任意有限的非负实质量细分给出最小值，构造两块达到。用自然对数，最小值为少数质量乘 2 log 2。 |
| [Link](Link.lean) | 3 | 任意公共先验下的联合质量保持性，绝对值和与分析性细分的等价，接入有限策略阈值。 |
| [Experiment](Experiment.lean) | 4 | 把可随机化的策略及投票的实际错误接回前述支付。active_risk_iff 给出预算内最坏错误的一范数充要条件，risk_entropy_iff 给出允许不改善错误的细分时的熵形式。 |

## 从 Part I（`passive/`）复用

| 文件 | 数量 | 作用 |
|---|---:|---|
| [Orbit](Orbit.lean) | 5 | 共同中心、响应凸包和二元观测装置等价。 |
| [UnknownMemory](UnknownMemory.lean) | 5 | 分组凸混合与凸包，工况自由组合时的统一参考方向。Deployment 直接用 mixtures_hull。 |
| [Testing](Testing.lean) | 6 | 记录上的签名、一范数和固定试验的风险。 |
| [Uniform](Uniform.lean) | 7 | 乘积律、经验误差和独立重复有限字母的一致检验。 |

## 纸笔与计算证明的边界

- 连续来源（见 [卷四英文专著](../../../paper/main.pdf) §5）中从物理核构造 Emulate 与 Obscure 的无原子分割、微块相位随机化、截断、耦合与一致集中是纸笔证明。Lean 中的签名定理显式要求这两项性质。连续来源覆盖推论的全套物理实例尚未机械化。
- 开关与读出、匹配装置（见 [卷四英文专著](../../../paper/main.pdf) §6）中的连续响应构造、设置数下界的开集论证、单一汇总数的测度表述、随机分组、最坏样本量、试次最小性和置信区间在正文或程序中核验。
- 主动推断与 SAC（见 [卷四英文专著](../../../paper/main.pdf) §8）中的一次性地址装置达到构造及 SAC 原文到标量熵的转写由正文给出。Lean 没有重新证明 SAC 原稿，也没有对主动推断的通用算法作最优性声明。
- 复位与残余记忆（见 [卷四英文专著](../../../paper/main.pdf) §7）中一般多项式权重的存在、微块实现和整条受控记录的亲和度下界由纸笔证明。Lean 的一般矩等价显式要求已找到有界试验函数和达到相同值的插值系数。
- 步态回放（见 [卷四英文专著](../../../paper/main.pdf) §8）由独立整数程序、有限枚举和表格证书核验。Lean 的抽象交换或矩阵命题没有代替数据核对。

## 如何复建

使用 Lean 4.34.0，mathlib 提交 5ed2965256430c3649e86755f9576b54eca72435，依赖已在本地构建。进入 `vol4/lean/active/` 目录运行

    python -B check_lean.py

请将 MATHLIB_PACKAGES 设为包含 mathlib 及其依赖目录的 packages 文件夹，内含各包的 .lake/build/lib/lean。构建器从本目录 lean-toolchain 选择编译器，以导入图排序，单文件 `-j2 -DwarningAsError=true`，每文件 180 秒上限。完整构建通过后才更新 lean-verification.txt。中间产物保存在 work/lean。无需下载本项目之外的 Lean 原稿，已使用的 Part I（`passive/`）模块均随包附上。
