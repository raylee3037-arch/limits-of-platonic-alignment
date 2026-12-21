# Volume IX · Lean 4 机器证明范围

Lean 4.34.0。构建覆盖 22 个模块、134 条具名定理或引理。详见 [逐条依赖报告](lean-verification.txt) 和 [复验方法](REPRODUCE.md)。报告中的公理依赖均在 `propext`、`Classical.choice`、`Quot.sound` 内。脚本把编译警告视作错误，为每一具名结果插入依赖查询，并检查报告集合与声明一致。

## 自上而下核对

|论文位置|可直接读的 Lean 入口|机器证明到哪里|
|---|---|---|
|定理 1.1，附录 A、B|[Training](proof/Training.lean)、[Batch](proof/Batch.lean)|二次型漂移下界、谱余空间的数值间隙、公共标架误差、经验名单行方差、双向条件熵所用的对数界及列表规模代入。训练算子不变空间、最优解达到和仿射消元在论文。|
|定理 2.1，附录 C|[Disclosure](proof/Disclosure.lean)|加权独立对比的协方差推论、行偏离与最大权重、参照律的正确猜中概率、似然比拆分及总误差预算。信道的条件独立、紧凸包极限和有界和尾概率的应用在论文。|
|附录 D、E|[Kernel](proof/Kernel.lean)、[Cyclic](proof/Cyclic.lean)、[History](proof/History.lean)、[Partial](proof/Partial.lean)|从任意合法循环字后验和二坐标推前出发，证明核见证、卷积估计、碰撞界、条件偏离、熵下界、按历史求和，以及随机再披露第三项的有限长度下界。多份块证书的加权 Fourier 算子估计在附录 E。|
|定理 3.1，附录 F|[Moments](proof/Moments.lean)、[Compression](proof/Compression.lean)、[Joint](proof/Joint.lean)|诱导张量与局部收缩交换、白化 Gram 补齐、Gram 像空间相等。给定公开与私有写入、中心等距基、核基、另两腿及任意矩验收谓词，原始概率形式和因子形式的可行性双向等价。正文的伪逆形式通过标准实 Gram 分解换算。|
|式 (3.3)，附录 F、G|[Supply](proof/Supply.lean)、[WhiteEnergy](proof/WhiteEnergy.lean)|给定各后验表的实际直径界及每个通道的收缩系数，证明方差的双副本恒等式、碰撞熵和峰值两种预算、全部通道的同时能量上界。公开格内原始答案直径控制条件均值直径这一步用凸包性质。|
|附录 G|[Slice](proof/Slice.lean)、[Calibrated](proof/Calibrated.lean)|从正交投影的 Gram 条件、投影消去与缺失迹预算，证明参考对角和实测对角两种 Frobenius 界。逐事件符号保距见 Moments。符号类的乘法闭包与全部空间分类在论文。|
|定理 4.1，附录 H、I|[Bit](proof/Bit.lean)、[FourPrice](proof/FourPrice.lean)|二元熵幂级数估计、任意有限私有分布的条件方差价格、预算积分、两种增益阈值的双向标量化与排程概率。三端 Gram 的谱分解与最优标架的选择在论文。|
|定理 4.2，附录 J|[Critical](proof/Critical.lean)|从三行的单位现在与未来系数、归一实测对角、三条行和约束及排列，证明锐下界。证明临界主子式与价格公式等价。等号方向刻画、独立标记补齐与一般 Schur 消元见论文，原表重建见 [critical.py](checks/critical.py)。|
|定理 5.1、5.2，附录 K–M|[TimePrice](proof/TimePrice.lean)、[WhiteEnergy](proof/WhiteEnergy.lean)、[Moments](proof/Moments.lean)|在声明的谱点规则下比较两条相邻边与对角，证明乘积切片数的二项式估计、混合边范数标量界、低阶 Bessel 计数及弱随机写入的边缘和矩公式。谱点存在、紧支撑定理、超收缩张量化及全部渐近论证没有在本项目中重证为 Lean。|
|定理 6.1，附录 N–Q|[Information](proof/Information.lean)、[PosteriorCost](proof/PosteriorCost.lean)、[GainBudget](proof/GainBudget.lean)、[Sharp](proof/Sharp.lean)、[WhiteEnergy](proof/WhiteEnergy.lean)|私有分割的碰撞预算、不等权熵界、强相关见证排斥、能量计数、指数函数弦界及零公开偏离时的有限价格。群字符展开、低增益四相估计、指数极限和高位串解码的论证在论文。|

## 最值得先查的五个入口

1. `Recall.joint_test` 把写入后直接算三重矩与先在原始张量求有效系数再检查白化补齐连在一起。Lean 版本把原始过去函数保留为逐点列向量，$L=KJ$，$J$ 是记录中心基的合成矩阵。若 $U$ 为核的等距合成矩阵，就用小因子 $V$ 表示剩余 Gram。等式检查本身不需要先假定 $K$ 是概率核，概率解释需另满足行和、非负及其边缘条件。
2. `Recall.cyclic_entropy` 接受任意 `FourLaw`，包括非均匀或稀疏后验。由它推出 $H(v)\ge5-\log_2(1+30\Xi(v))$。形式化用自然对数，所以右边的五位写成 $5\ln2$。
3. `Recall.partial_archive` 对任意条件格加权。给定链式信息下界和总条件偏离预算 $K$，得到循环表的有限下界 $n(4+\theta)\ln2-(5+25\theta)K$，这对任意跨份联合编码都有效。链式信息解释、达到率的码本和尾界见附录 C、D。
4. `Recall.four_state_crosstalk` 用完整三列的行坐标证明 $(1/2+\sqrt2)/3\le\varepsilon^2$，比 `Recall.measured_slice_bound` 在两切片时给的 $1/2\le\varepsilon^2$ 更强。`Recall.critical_minor` 再确定等号分支中的能量价格。

5. `Recall.supply_count` 同时保留每个公开格的直径和熵。论文式 (3.3) 是取所有格中最大直径再平均的简式。此界与三阶切片上界取小使用。

## 关于 ATG 与 SAC

`TimePrice.Collinear` 将 ATG 的直和价、局部限制与相邻共享指标值显式放在结构字段里。\(\varphi(R)\le2\sqrt N\) 是这些假设的推论。下界使用紧支撑定理，出自论文引文。SAC 只用已经在 Volume VII 说明的同背景标量扇区做条件供给换算，信息量的自然对数和比特转换见各价格模块。本目录没有把扇区理论或 SAC 14.3 声称为已机器证明。
