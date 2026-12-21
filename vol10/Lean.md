# Volume X · Lean 4 机器证明覆盖范围

使用 Lean 4.34.0 和固定版本 mathlib。命名空间为 Release。共 22 个模块、170 条具名定理或引理，其中 12 条复用自 Volume IX 的两个基础模块，另 158 条在 Volume X 中给出。代码按依赖关系分别编译，对每条声明执行公理审计。最后一次汇总读取已成功编译、源文件和依赖均匹配的结果。详见 [逐声明审计](lean-verification.txt) 与 [复现步骤](REPRODUCE.md)。

## 三条可沿着源码追踪的证明

**临时选题的单件价格。** [Posterior](proof/Posterior.lean) 的 Flat 包含非负、归一化和六个均匀二项试验。由 [Early](proof/Early.lean) 的 truthful_density 得到早答后验的刚性。[Reach](proof/Reach.lean) 的 serves 表示题前后验要能扣去指定质量的两种早答并留下一张合格等待表。把未使用的正负差约束放宽有利于控制器，因而仍可作下界。late_question_price 对同一后验同时假设两个方向的这种分解，推出
\[
 (5+(p+q)/2)\ln 2\le \mathrm{ent}(v).
\]
这里 $p,q$ 是两个问题的条件早答概率，和训练换题率无关。ent 使用自然对数。二元熵不等式、傅里叶能量、系数上界均有形式证明。将物理晚到的独立问题化为两个分解，以及把单件下界逐拍相加，见论文附录 G 。

**单件状态阈值。** [Thresholds](proof/Thresholds.lean) 依次使用 cell_minimum、early_minimum、intermediate_peak、all_required。条件服务率超过 0、$1/2$、$2/3$，所需状态数分别至少为 52、62、64。intermediate_peak 用的是条件后验支撑的基数，给定其他前缀仍适用。[Reach](proof/Reach.lean) 的 interior62_count 与 interior62_prices 逐字验证 62 态构造与两个剩余密度。[Context](proof/Context.lean) 的 split_other 和 [Menu](proof/Menu.lean) 的 split_early、split_one_per_pair 处理分裂表。

**另一种单题序列机制。** [Tree](proof/Tree.lean) 递归定义 Can，预算按 $32^n+20u$ 个叶子，奖励为早答次数期望乘 $32^n$。tree_bound 对所有这种决策树给出支持直线下界。[Fill](proof/Fill.lean) 的 finite_optimum 在相邻整数门槛之间构造达到界的树，并对所有更小预算的树证明最优性。这是任意深度的归纳。论文附录 F 另证物理策略可以约化到这类树，以及怎样按真实输入的条件分布写入。

## 按模块查找

|主题|文件与具名结果数|机器核验的内容|
|---|---|---|
|训练比较|[Frame](proof/Frame.lean) · 7|分数展开、不等式常数、偏离界、相关性与独立缺档的代数部分|
|两率比较|[Rates](proof/Rates.lean) · 8|向量值四次多项式相消、投影余项界、同端和异端标量估计|
|驻点条件|[Differential](proof/Differential.lean) · 4|在明确驻点、分数与乘子约束下，实内积空间上的 two_rates 推出距离下界|
|不同观测与头|[Views](proof/Views.lean) · 5|两次交换间的投影差恒等式、惩罚控制和异类头可用的率差|
|基础信息量|[Information](proof/Information.lean) · 6|Volume IX 的对数、熵和碰撞界|
|名单|[Disclosure](proof/Disclosure.lean) · 6|Volume IX 的加权表偏离和猜测概率界|
|可执行性|[Flow](proof/Flow.lean) · 6|正质量分支条件化、零行处理、Bayes 写入、行求和与熵差累计|
|三重标签|[Clock](proof/Clock.lean) · 9|模四字符、平移、朝向公式和有限反演|
|六表反演|[Posterior](proof/Posterior.lean) · 6|从 Flat 到六个剩余系数、平移互补和单点上限|
|早答|[Early](proof/Early.lean) · 7|真值约束决定唯一后验，平局质量和支撑数|
|公开细化|[Refinement](proof/Refinement.lean) · 8|系数与价格不等式、漏掉一个允许状态的误差下限|
|二元熵|[Binary](proof/Binary.lean) · 6|中值定理证明二元熵下界，配对得到熵亏损不超过平方偏离|
|两种问题|[Context](proof/Context.lean) · 12|任务平移、漏平局字、标准系数和 Parseval、六项系数上界到熵下界|
|共同根后验|[Reach](proof/Reach.lean) · 12|四个偶校验面、两种早答余量、临时题熵价、62 态构造|
|单件峰值|[Thresholds](proof/Thresholds.lean) · 13|支撑下界、两题同时非平局的缺字计数、三个提前服务门槛|
|答复类型|[Shapes](proof/Shapes.lean) · 5|每对坐标的允许字、关联数与三类答复计数|
|对偶价格|[Capacity](proof/Capacity.lean) · 5|由行权和得到熵上界、等号条件和整字消息的收费|
|四段曲线|[Curve](proof/Curve.lean) · 7|每个 $r\in[0,1]$ 都有满足 Plan 的分配及互补条件|
|整数树下界|[Tree](proof/Tree.lean) · 10|所有抽象树的奖励与叶数不等式|
|整数树可达|[Fill](proof/Fill.lean) · 8|连续整数区间的分配和精确最优树|
|日程|[Calendar](proof/Calendar.lean) · 12|最长路最小性、位置不重叠、账单递推、带符号见证逐点计算|
|消息菜单|[Menu](proof/Menu.lean) · 8|四环和三角形的提取器、星形矛盾及分裂单元|

## 仍由论文承担的步骤

* 从总体预测损失到梯度、能量和算子估计的完整推导，包括不同观测空间上的共同函数限制、任意头的单射扰动和最优集达到。two_rates 的假设可在类型中逐项查看。
* 从任意物理策略构造流量多面体、凸包极限与长名单的概率论可达证明，包括附录 H 的辅助成功标记。因果核和紧致性没有整体形式化。
* 将字级关联数、对偶熵界和分配方案组合成连续价格曲线的全部步骤，时机受限时的均衡分配，任意旧记录的六点中位数证明。
* 从物理策略到抽象树、日程及菜单下界的完整组合，临时点题时乘积误差的渐近估计。星形额外价格还有独立的有理数枚举。

这些结论的人工证明、有限枚举和机器证明分别记录。具名结果的数量不代表整篇论文已有端到端形式化。
