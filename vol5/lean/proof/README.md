# Volume V · Lean 4 证明与论文对应

从 [Population.lean](Population.lean) 的 `population_exact` 和 `population_approx` 开始读恒等预测器部分。可学习预测器从 [Infimum.lean](Infimum.lean) 的 `pred_optimal_iff` 开始，接 [Learned.lean](Learned.lean)。所有新增声明都在 `Platonic` 命名空间。完整清单及每项公理依赖见 [lean-verification.txt](../lean-verification.txt)。

## 论文与形式化的约定

- 论文用行向量与右乘，Lean 用欧氏空间向量和线性等距同构。`Rotation m` 允许反射。`gram f s t` 是对同一批带标签事件的内积，包含跨时刻、跨环境的项。
- 论文的损失与预算是每坐标的平均平方值。Lean 的 `positiveCost`、预测损失、`err` 和联合组预算使用各坐标平方和。对应预算要乘 $m$。概率权重的归一化在使用时指定。
- `Native` 输入有限历史的正边缘、正样本联合律、谱分解、一个由前 $m$ 个方向生成的白化基准编码。`action` 要求谱算子在中心化空间上实现给定联合律。未用的常数方向可赋予低于全部中心化特征值的值。`Clean` 要求截断处分裂的特征向量是中心化的。Lean 对这些假设下的推论作验证，不从浮点矩阵构造精确特征分解。
- `TopCondition` 用投影功率描述最优面。严格高于截断值的功率为 1，严格低于的为 0。`Invisible` 要求发生分裂时该层每个基向量在每个部署历史上为 0。`FactorGram` 给出宽度恰为 $m$ 的向量实现，允许零列，对应正半定、秩至多 $m$。
- [Learned.lean](Learned.lean) 的 `validCols`，保留实际条件均值相容性。剪枝的抽象结论把必选子空间先固定成若干指定列。论文用正交换基与维数把子空间表述同这一表述连接起来。

## 主稿逐模块入口

表中的编号对应 [Volume V 英文专著](../../paper/main.pdf)。项目共新增 18 个模块、138 个定理与引理声明。`Prior/` 的 20 个模块、131 个声明为第二卷（Vol. II）的既有依赖，另行计数。

| 文件 | 声明数 | 论文位置 | 主要入口 | Lean 验证的内容 |
|---|---:|---|---|---|
| [Orbits](Orbits.lean) | 9 | §1，定理 1 | `gram_rotation`、`independent_iff`、`common_iff`、`semantic_iff` | 任意事件集上 Gram 等价与正交变换。独立选择、所有跨端对、预先固定一个目标及状态函数。 |
| [Interpret](Interpret.lean) | 6 | §§1–2 | `sym_valid`、`sym_cost`、`faithful_state_iff`、`state_must_be_recoverable` | 有向联合律的对称化，忠实状态的双向纤维判据与单端可恢复性。 |
| [Spectrum](Spectrum.lean) | 10 | §2，定理 3 | `native_excess`、`native_iff`、`near_iff` | 以给定的有限谱分解刻画原始白化损失的精确最优和训练容差。 |
| [Visible](Visible.lean) | 8 | §2，定理 3 | `forced_power`、`scaled_gram`、`invisible_freezes` | 从谱投影的功率条件得到共同内积核，证明不可见性充分。 |
| [Exchange](Exchange.lean) | 9 | §2，定理 3 | `two_exchanges`、`split_forced_zero`、`frozen_iff`、`coverage_iff` | 交换截断处基向量，并用两组有理正交组合检测交叉项，证明必要性和全覆盖特例。 |
| [Population](Population.lean) | 11 | §§2–4 | `population_exact`、`population_common`、`full_coverage`、`population_pooled`、`population_approx`、`population_near`、`population_anchor` | 允许各端字母表、正样本律和历史映射不同。把原始最优解与近优解的测试化到谱条件。 |
| [Joint](Joint.lean) | 5 | §4，定理 12 | `fixed_block_iff`、`all_block_iff`、`anchor_iff`、`sign_triangle` | 用同一组宽度为 m 的向量实现所有 Gram 块，涵盖指定目标与符号约束。 |
| [TimeRisk](TimeRisk.lean) | 14 | §4 | `pooling`、`charge_nn`、`zero_charge_iff`、`scalar_flip` | 合并环境所付的额外代价，等号条件与标量反号情形。 |
| [Horizon](Horizon.lean) | 5 | §4 | `horizon_iff`、`pointwise_iff` | 固定输出时，用乘积拓扑中的闭约束检验任意长时间上的同一组旋转。 |
| [Phase](Phase.lean) | 5 | §5，定理 14 | `phase_budget_iff`、`phase_value` | 化到两个主角正弦平方之后，证明上界和达到上界的分配。 |
| [Conditional](Conditional.lean) | 10 | §6 | `prediction_split`、`compatible_iff`、`predictor_hits_iff` | 两次条件独立未来的平方损失分解、相同输入对条件均值的约束。 |
| [Prune](Prune.lean) | 10 | §6，定理 16 | `never_cut`、`stable_at_rank`、`consistency_iff` | 在一般线性读出与均值差测试下，证明必要性、降维停止和一致性对应。 |
| [Perturb](Perturb.lean) | 8 | §6，引理 15 | `detect`、`residual_read`、`tilt_orth`、`tilt_limit` | 选取同时区分有限多对的向量，扰动一列，保持正交并收敛。 |
| [Density](Density.lean) | 5 | §6，定理 16 | `pruned_dense`、`pruning_iff`、`closed_test_iff` | 保留指定的必选列且至少有一列可动时，证明相容解稠密、存在判据和闭测试等价。 |
| [Infimum](Infimum.lean) | 9 | §6，定理 16 | `compatible_dense`、`spectral_inf`、`pred_optimal_iff` | 在全中心化空间中逼近，确立下确界和实际极小化条件。 |
| [Limits](Limits.lean) | 4 | §6，定理 21 | `strict_approx`、`approx_closed_upper`、`limit_iff` | 证明所有严格正容差的闭包之交等于未删减谱最优族。 |
| [Learned](Learned.lean) | 6 | §6，推论 17 | `pred_exists_iff`、`pred_exact`、`pred_approx`、`pred_anchor` | 对保留了均值相容性的实际最优列族，证明非空、精确、联合近似和目标判据。 |
| [Sensitivity](Sensitivity.lean) | 4 | §7，定理 22–23 的部分步骤 | `gain_lower`、`gain_witness`、`gain_obstruction`、`gain_rate` | 四状态约束化为标量后的下界及取等代数，一般深度递推式的归纳界。 |

编号对应的是相关段落。特别要留意四个边界。

1. `population_pooled` 给出对所有最优帧的精确 Procrustes 检验。英文定理 8 的正定矩阵支撑函数对偶、命题 9 的单约束凸化、命题 10–11 的尖锐代价和几何补全在正文中证明。
2. `phase_value` 证明两个标量的极值。具体历史模型、主角分解与每一点可实现性的论证见英文第 5 节。
3. `limit_iff` 处理所有正容差趋于零。给定任意固定正容差的边界等式还要用谱非最优平面的局部改进，见定理 21。
4. `gain_rate` 输入一步误差递推。导出递推的几何论证、斜率可实现性、任意深度的反例构造与最坏指数必要性，均见英文第 7 节。数值程序单独核验，不在 Lean 的认证范围内。

## 同谱补充

[四状态反例（Volume V §8）](../../paper/main.pdf)是主稿完成后增加的独立补充。[OrbitRange.lean](../supplement/OrbitRange.lean) 另核验 29 条代数声明，计入附录后共有 39 个模块、298 条声明，其中新增 167 条。具体形式化边界列在补充笔记末尾。[补充清单](../supplement/verification.txt)可以在项目根目录用 `python -B supplement/check.py` 生成。

## 复建

在本目录的上一级运行 `python -B check_lean.py`。所需版本为 Lean 4.34.0 与 mathlib 提交 `5ed2965256430c3649e86755f9576b54eca72435`。用 `MATHLIB_PACKAGES` 指向包含 mathlib、其依赖和已编译 olean 的 Lake packages 目录。工具也会查看项目本地 `.lake/packages` （请通过环境变量指定预编译 Mathlib packages 目录）。使用 elan 时由 [lean-toolchain](../lean-toolchain) 选择版本。

脚本扫描源文件及导入，按依赖次序写入 `work/lean` 后重建，为每个公开定理与引理附加 `#print axioms`。使用 2 线程，警告视为错误，每模块限 180 秒，整轮限 1800 秒。仅接受 `propext`、`Classical.choice`、`Quot.sound` 这三个标准公理及其子集。无参数执行完整重建并写出审计清单。开发时可用 `python -B check_lean.py --resume Learned Population` 复用源文件和依赖匹配的缓存，这一命令不会替换全量清单。

[返回卷五说明](../../README.md)
