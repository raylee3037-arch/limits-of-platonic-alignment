# Volume III (Reuse) · Lean 4 核验范围

[Volume III 英文专著](../../../paper/main.pdf) · [复现说明](../../REPRODUCE.md) · [逐条公理记录](../lean-verification.txt) · [复核脚本](../check_lean.py)

六份源文件共 50 条定理。`StableViews` 是共同命名空间。最直接回答复用问题的是 `shared_frames_iff` 和 `overlap_iff`。

| 文件 | 数量 | 核验内容 |
|---|---:|---|
| [Compatible.lean](Compatible.lean) | 8 | `cone_alternative` 证明线性像和开凸锥的分离二择。`positive_open`、`positive_convex` 处理一族正定自伴因子。`polar_criterion`、`shared_frames_iff` 消去跨环境共用的系数，保留允许的白化标架和误差。`compact_uniform_iff` 给出紧参数、闭约束下的有限子集判据。 |
| [Reuse.lean](Reuse.lean) | 8 | 一维单位化、闭凸包射线判据 `ray_alternative`、指定目标 `shared_scalar_iff` 和固定联合目标公式 `shared_system_iff`。 |
| [Overlap.lean](Overlap.lean) | 7 | 同一输入上的拼接。有限字母表一维版本 `overlap_iff` 从实际均值、方差推到正仿射相容，且证明逆向。另证换算相乘和两个取值确定正仿射换算。 |
| [Bounds.lean](Bounds.lean) | 14 | `simultaneous_fit_iff` 把归一化误差化为正比例副本上的二次约束。`skew_zero` 和 `rank_exclusion` 给出反对称项与排除原理。另含自由目标的必要不等式、正比例副本的约束和角度在二次型变化下的充分界。 |
| [Obstruction.lean](Obstruction.lean) | 8 | 共同字典的能量上界 `dictionary_obstruction`、等行和下的达到条件 `normalized_center`、排除二维的 `one_correction`、单射输入可查表，以及两环境一比特翻转的不可行性。 |
| [Detection.lean](Detection.lean) | 5 | `hit_bound` 给出有限并集界。`same_transcript` 证明同端无重复的记录在固定输入置换上求和相同。`average_risk`、`complement_total` 和 `detection_lower` 把它转成任意随机判别器在某个固定编码下的最坏错误率下界。 |

## 从抽象定理到本文的对象

- `realizes` 的含义是同一参数在每个环境等于所选标架乘一个正定自伴因子。白化后的极因子唯一性、由此得到的协方差平方根表示，以及把分离泛函改写成迹配对的半正定矩阵条件，见理论篇第 1、2 节。`allowed` 指定目标规则。各环境维数不同时可等距嵌入直和，并限制目标落在相应环境。传感器标架由正定因子可逆性自动落在该环境。各端参数维数不同时可用直和与相应投影。
- `compact_uniform_iff` 直接假定紧性和闭性。如何通过有界规范化及统一的最小奇异值下限得到这些前提，见理论篇第 5 节。`bounded_angle_transfer` 证明可迁移的充分不等式，尖锐最坏值的达到构造另在正文。
- 通用的 `calibrated_glue_iff` 是集合上的拼接定理。连续分布共同测度下的几乎处处版本、所有基本闭路一致时的生成树构造，见理论篇第 6 节。
- 有限世界的 Walsh 展开、实际行和及达到构造见 [Volume III 英文专著](../../../paper/main.pdf)，具体有限表用 [sign_world.py](../sign_world.py) 全枚举核对。Lean 的能量不等式要求字典恒等式和行和界作前提。
- `detection_lower` 允许两种潜在数据表有不同的有限样本空间。假定它们各自在每端无重复的记录概率至少为 $a$，则对任意随机化判别，至少一侧存在固定编码使错误率不低于 $a/2$。把字母碰撞概率代进去、连续边缘构造和正向抽样保证见 [Volume III 英文专著](../../../paper/main.pdf)。
- 观测矩阵、整数乘子和具体上下界由伴随实验归档中的整数证书脚本独立核验。Lean 源文件不读入实验数据。对 50 条 Lean 定理的核验不等于把 Python、观测数据、整篇文章全部形式化。

## 复核

在 `vol3/lean/reuse/` 目录运行 `python -B check_lean.py`。需要 `elan` 或 PATH 中的 Lean 4.34.0，以及已编译的 mathlib 与其依赖。mathlib 固定在 `5ed2965256430c3649e86755f9576b54eca72435`。依赖包目录默认读 `.lake/packages`，本机也可复用已有依赖。其他位置可设置环境变量 `ORGANIZATION_PACKAGES` 指向包含 `mathlib` 及其同级依赖目录的绝对路径，保留 mathlib 的 Git 版本信息。

脚本检查版本，用两线程、警告视为错误、每份 180 秒上限生成 `work/lean/` 下的对象文件。完整运行会逐条比对 `#print axioms`，只允许 `propext`、`Classical.choice` 和 `Quot.sound`，并更新根目录的核验记录。
