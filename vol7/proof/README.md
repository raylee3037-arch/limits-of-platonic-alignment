# Volume VII · Lean 4 证明索引

### 从哪三个命题开始

1. [ActiveCarry.lean](ActiveCarry.lean) 中的 `active_carry_iff` 与 `single_probe`。在非零进位、正的低位字长 $d$、$0\le r\le d$ 下，存在满足 `Worked` 的通道恰好当 $d\le r\,2^p$。取 $d=64,p=1$，32 个私有位可行，31 个不可行。这里 `Worked` 同时量化分组、读出、实际正质量标签和执行条件。每个问询叶的活动标签上限为 $|I|2^{d-r}$。
2. [ActiveLaw.lean](ActiveLaw.lean) 中的 `active_minimum`。换成“是否等于指定键”的仪器后，公开标签数也进入最小私有字母表。`batch_curvature` 把全表训练对齐与条件增量的二阶导数联系起来。两种仪器用不同预测对比，不能共用一个容量公式。
3. [EndToEnd.lean](EndToEnd.lean) 中的 `three_independent`。三台训练器分别从实际六相位、三十记录的白化二列优化问题中选取任意总体最优解。对所有选择都存在三张固定正交矩阵使所有输入同时相等，当且仅当选用轮换配对。`experiments_live` 处理空最优集的风险。

可顺着 [PhysicalPrice](PhysicalPrice.lean) 中的 `physical_price` 看所需的高低位编号，顺着 [ParityAlignment](ParityAlignment.lean) 中的 `probe_bits_iff` 看恒等预测头的损失。它们以研究中明确给出的压缩正样本律为输入，三台采用同一种仪器律，最优表各自独立选择。把整条空间物理链约化成该律、允许不同装置以及三种头的统一谱论证在论文内给出。

### 两个代价问题

- [MaskCover](MaskCover.lean) 的 `mask_certificate` 给出任意后验分布的有序对权及其代价下界。[MaskRealize](MaskRealize.lean) 的 `one_slot_release` 把费用不超过一位的交付转成二态构造的矩阵条件，保留所有字符的对角值并清掉非对角项。[ResetEntropy](ResetEntropy.lean) 的 `reset_from_cells` 与 [ResetPrice](ResetPrice.lean) 的 `equal_tariff` 给出两位数值例的下界与取等限制。[ManyBits](ManyBits.lean) 包含整数相邻大小限制、对偶、矩界和极限端点恒等式。
- [OptimalReport](OptimalReport.lean) 和 [RelayValue](RelayValue.lean) 中的 `report_all`、`relay_cycle`、`unique_report` 等处理循环调度的标量优化、根隔离和可行矩界。前面的信号生成、后验矩阵化和标签等号分析见论文。不能仅由根的存在推出一个物理策略最优。

### 反馈与延迟记录

[PulseWord](PulseWord.lean) 的 `finite_word_fails` 与 `three_refresh` 分别证明任意有限的预定脉冲不能消除相关、三步反馈对每个允许的起点和标记把任意实值测试函数送到均匀平均。[DelayedTangent](DelayedTangent.lean) 的 `three_cell_lower` 从单点切触和正曲率条件、总体矩限制、私有费用的分格下界推出任意有限标签表的总价下界。它用到 [DelayedCell](DelayedCell.lean) 的弦不等式和分格推导。切点是用自然对数定义，乘子相应乘以 $\ln 2$。具体根的存在、上界取等和真实训练对向算子的推导见[中文稿](../math/一拍之后.md)与论文。区间证书由 [pulses.py](../checks/pulses.py) 独立计算。

### 验证范围

[完整输出](../lean-verification.txt) 记录 88 个新模块的 583 条公开定理和引理，以及 26 个 [旧模块](Prior/) 的 183 条。检查器将源码逐个交给 Lean 4.34.0，加上逐条 `#print axioms`。审计接受的基础公理仅为 `propext`、`Classical.choice`、`Quot.sound`。未使用 `sorry`、新增公理或 `native_decide`。首次从空本地证明缓存编译 97 个模块，随后对同一批来源逐次增补 7、4、1、2、3 个模块并复核复用的源码与日志，汇总结果 114 个模块、766 条。最后将 114 个模块同时导入同一个 Lean 环境，检查可共同使用。由 Python 检查器在原文件逐个添加审计行，保存在 `work/lean`。

[论文的形式化范围附录](../paper/sections/checking.tex) 把直接命题、部分形式化的推导、解析结果与整数证书分列。一般的动态规划、后验对偶、完整的平均最小值与尺度极限、三种预测头的尖锐近优分析、步态判断没有全部转成 Lean。实验的整数证据由 Python 任意精度整数核对。

### 在项目根目录复核

使用 `lean-toolchain` 指定的 Lean，准备同一版本已编译的 mathlib 和依赖。`MATHLIB_PACKAGES` 指向同时含有 `mathlib/.lake/build/lib/lean` 和其余包的上一级目录。版本固定为 `5ed2965256430c3649e86755f9576b54eca72435`。优先读环境变量，其次项目下的 `.lake/packages`。

```powershell
python -B check_lean.py
python -B check_lean.py --resume ActiveCarry EndToEnd MaskRealize ManyBits
```

第一条按依赖顺序重建所有项目模块并出完整审计。第二条只核对子图，重用来源、依赖、版本和完整日志匹配的本地对象，不改全量审计文件。只想检查交付包里的源码和清单能否逐一对应，可用 `python -B verify.py`。清单检查无需 Lean，不能代替执行 Lean。

### 模块索引

文件按数学依赖分组。所有新声明都在 `Suspension` 命名空间，早期声明保留当时的命名空间。每组只说明该组涉及的步骤。一个文件的存在不能代替检查对应定理的假设。

| 用途 | 模块 |
|---|---|
| 执行、可供给性、切口与可达输入 | [Routes](Routes.lean) · [Actions](Actions.lean) · [Cuts](Cuts.lean) · [Targets](Targets.lean) |
| 固定解与最优集、近优、校准 | [Faces](Faces.lean) · [Fitted](Fitted.lean) · [Optimizer](Optimizer.lean) · [Deployment](Deployment.lean) · [Coupling](Coupling.lean) · [Residual](Residual.lean) |
| 条件扩展、熵与主动选择 | [Probes](Probes.lean) · [Extensions](Extensions.lean) · [Belief](Belief.lean) · [Prices](Prices.lean) · [HiddenEntropy](HiddenEntropy.lean) |
| 进位门的记录核、严格优胜与可见性 | [Exposure](Exposure.lean) · [Balanced](Balanced.lean) · [Channels](Channels.lean) · [Refresh](Refresh.lean) · [PrivatePlane](PrivatePlane.lean) · [Harmonic](Harmonic.lean) · [Feedback](Feedback.lean) · [Link](Link.lean) · [ProductChoice](ProductChoice.lean) |
| 具体正样本表与三端固定变换 | [ClockSix](ClockSix.lean) · [Design](Design.lean) · [Sixty](Sixty.lean) · [Minimum](Minimum.lean) · [Separation](Separation.lean) · [EndToEnd](EndToEnd.lean) · [Independent](Independent.lean) |
| 探测叶、后验与分组 | [Actuator](Actuator.lean) · [Context](Context.lean) · [ProbeLaw](ProbeLaw.lean) · [ProbeBudget](ProbeBudget.lean) · [ProbeEnvelope](ProbeEnvelope.lean) · [ActiveLaw](ActiveLaw.lean) |
| 二进制字符、总支撑与块构造 | [Characters](Characters.lean) · [TupleBound](TupleBound.lean) · [FourierPrice](FourierPrice.lean) · [ReleaseBits](ReleaseBits.lean) · [BlockCover](BlockCover.lean) |
| 真实读出、执行条件与联合定价 | [ParityLog](ParityLog.lean) · [ParityAlignment](ParityAlignment.lean) · [PhysicalCode](PhysicalCode.lean) · [PhysicalPrice](PhysicalPrice.lean) · [ActiveCarry](ActiveCarry.lean) |
| 符号问题的平均价格 | [Dyadic](Dyadic.lean) · [BitJump](BitJump.lean) · [RoundLeaves](RoundLeaves.lean) |
| 近优角度、误差及允许的动作失败 | [ApproxRows](ApproxRows.lean) · [Decoding](Decoding.lean) · [Parallel](Parallel.lean) · [Stability](Stability.lean) · [Slack](Slack.lean) · [LinearSlack](LinearSlack.lean) · [Envelope](Envelope.lean) |
| 主动复位、任意字长与条件交付 | [ResetPrice](ResetPrice.lean) · [ResetEntropy](ResetEntropy.lean) · [MaskCover](MaskCover.lean) · [MaskRealize](MaskRealize.lean) · [ManyBits](ManyBits.lean) |
| 局部重置不变量、四状态谱界、干预与交付的联合价 | [ResetGate](ResetGate.lean) · [ResetTrade](ResetTrade.lean) |
| 连续操作、三步反馈、延迟标签与切线下界 | [PulseWord](PulseWord.lean) · [DelayedCell](DelayedCell.lean) · [DelayedTangent](DelayedTangent.lean) |
| 时间成本、轨迹记忆与门限 | [Stream](Stream.lean) · [Repeat](Repeat.lean) · [Serial](Serial.lean) · [Peak](Peak.lean) |
| 分布式观测、相容性及指令时序 | [Calibration](Calibration.lean) · [Pattern](Pattern.lean) · [Triangle](Triangle.lean) · [Cycle](Cycle.lean) · [Timing](Timing.lean) · [Loop](Loop.lean) · [Support](Support.lean) |
| 可见程度与有限次更新 | [Disclosure](Disclosure.lean) · [Iterate](Iterate.lean) |
| 共同调度和最优报告 | [Schedule](Schedule.lean) · [Relay](Relay.lean) · [RelayRoot](RelayRoot.lean) · [RelayValue](RelayValue.lean) · [OptimalReport](OptimalReport.lean) |
| 重置检验与经验判定 | [ClockPrice](ClockPrice.lean) · [Redraw](Redraw.lean) · [Empirical](Empirical.lean) |
