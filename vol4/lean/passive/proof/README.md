# Volume IV (Part I: Passive Identifiability) · Lean 4 证明边界

[卷四总入口](../../../README.md) · [卷四英文专著](../../../paper/main.pdf) · [复核脚本](../check_lean.py) · [逐定理公理记录](../lean-verification.txt)

Lean 4.34.0 与 mathlib 5ed2965256430c3649e86755f9576b54eca72435，命名空间 PhysicalID。10 个文件、70 条显式定理均以警告作错运行，通过白名单核验。使用的公理至多为 propext、Classical.choice、Quot.sound。脚本检查每一条顶层 theorem 的公理输出，不向 Lean 提交观测或数值结果。

| 文件 | 条数 | 核验的内容 |
|---|---:|---|
| [Observation](Observation.lean) | 11 | record_iff、physical_factor_iff、calibration_iff、one_recipe_iff 分别处理一份记录、穿过观测映射的分解、充分校准菜单和全体相容机制共用方案。另有不可读、背景变化、偏移、反向与第二端的例子。 |
| [Testing](Testing.lean) | 6 | signed_separation 在有限记录坐标中用开一范数球作分离。finite_test_iff 由整份记录分布和标签出发，双向证明最坏错误预算的判据。概率非负由统计解释要求，分离代数只用总和为 1。 |
| [Uniform](Uniform.lean) | 7 | 定义有限独立乘积律。从头验证 run_dist、run_variance、empirical_bound、test_needs_gap 和 gap_gives_test。uniform_iff 对任意世界族和有限单次字母表证明任意正错误率都可达与相反世界记录律正分离等价。 |
| [Graph](Graph.lean) | 5 | 共现边到等价闭包、精确非平凡二分、相对重标号、公共方向上的能量必要界及方向冲突。 |
| [Orbit](Orbit.lean) | 5 | common_center_iff、response_hull_iff、binary_device_iff、apparatus_orbit。以同一个参考空间的等距观测表示和条件均值的内积恒等式为假设，消去逐环境自由目标与固定参考读出。 |
| [Moments](Moments.lean) | 10 | 二元嵌套相关、赔率坐标、锁存条件响应代数、增益校准、统一矩扰动、缺边差距系数和残差恒等式。 |
| [Threshold](Threshold.lean) | 4 | chain_start、chain_pair、chain_step、chain_criterion。由任意旧链的证书产生新链证书，并证明 $k r^2\le1$ 恰为通过条件。旧响应内积按最后一行递推为前提，Moments 给出嵌套情形所用的标量恒等式。 |
| [Boundary](Boundary.lean) | 9 | 将三端判据齐次化，证明相邻必要条件，消去非负二次式中的中间坐标，覆盖系数为零的端点。missing_cutoff 是按两条已知边反求缺边临界值的两个分支。 |
| [UnknownMemory](UnknownMemory.lean) | 5 | mixtures_hull 证明有限个非空凸集的并的凸包可以用每组一个向量表示。uniform_reference_iff 给出定理 13 的量词交换。mixture_upper 核对逐项上界在非负权重下的传递。 |
| [Grid](Grid.lean) | 8 | finite_worlds_iff、paired_test_iff 对有限候选的双环境概率律给出判定条件。grid_identification 与 stagger_identification 从正弦原函数的增量、归一化概率律出发，证明单网格与交错两网格可统一判别分别等价于无相应整除频率。 |

## 哪些是纸面论证

形式化主线可以接受任何布尔任务标签，包括第三卷（Vol. III）的任意维数判定；这不意味着已将连续物理学、现场采样与 Lean 中的模型自动等同。分离定理换算成风险数值、菜单适应性推广、连续记录分离与频率模型的积分和样本界、传感器可逆性和条件期望的概率解释、图上维数计数与谱界、连续阈值积分、定理 14 与 15 的物理实现和区间递推、相位傅里叶论证、线性规划对偶、配对极值、浓缩不等式、候选族的混合判据和具体算例详见数学稿。计算记录的有理数证书另由 Python 复核。未形式化 Kim 的量子定理，统计判据不以其为公理。

## 复算

在项目根目录运行 `python -B check_lean.py`。脚本依次构建目录中的 .lean 文件，在 work/lean 下写入 .olean 和日志。脚本按照本地依赖顺序构建，Testing 先于 Uniform 和 Grid，Orbit 先于 Threshold 和 UnknownMemory。可用环境变量 MATHLIB_PACKAGES 指定含有 mathlib 及其已编译依赖的 packages 目录。脚本先找该变量、再找根目录 .lake/packages，指向预编译的 Mathlib packages 目录即可。运行时间取决于磁盘与工具链。本机串行构建约两到三分钟。
