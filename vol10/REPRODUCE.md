# Volume X 本地复核指南

从项目根目录运行。在 `vol10/` 目录下执行以下命令。脚本不下载数据，也不启动模型训练。Python 校验、Lean 编译和重排论文相互独立。若只想看答案，先读 [中文说明](README.md) 。

## 直接查询策略

~~~powershell
python -B policy.py late 62 1 --word 3001
python -B policy.py peak 2 1904
python -B policy.py peak 2 1904 --past 1012
python -B policy.py peak 2 1904 --past 3001
python -B policy.py write 1904 1012 1012
python -B policy.py read 1904 -- ++ 0
python -B policy.py rates 1 1/2
~~~

* late 按一件物体、两种均匀临时问题、精确训练判据查询。每个公开格的写入概率在题号到达前确定，格内动作才依赖题号。例中写入第一格的概率为 $1/3$，之后等待。写入第二格的概率为 $2/3$，之后提前回答负号。私人序号在各自格内均为 1。格内序号从零起，按 $(a,b,c)$ 字典序排列。初始混合与具体答复分开给出，便于检查因果顺序。
* peak 属于单一已知问题、复验后交全的整数预算实验。第二参数是状态数，和私有位数须作对数换算。1904 个状态能达到平均 $11/8$ 次早答。先见 1012 以后继续早答，先见 3001 以后等待。past 只接收此前已完成的物体。这个控制器在中间预算按 20 个叶子为一组分配，不必枚举所有叶子。
* write 与 read 演示该实验的一次写入和离线重放。示例前两件都无平局，因此写出公开序列 ++ 和私有序号 0。提前回答遇平局时写入器会独立抽取公平符号，多个结果都合法。read 参数中的双横线避免把以负号开头的公开串当作选项。每条输出分别给出复验前、复验后允许发布的内容，不能把整段重放预先发给训练器。
* rates 的两个比例分别是提前回答占比 $\alpha$ 和补齐占比 $\theta$。这是预告朝向题、固定正整段容差的一阶价格。返回的三种额外私存需加上分裂表的 4 位。若要导出自由选坐标策略，可运行下方命令。参数是已提前作答子集内的补齐率 $r$。

~~~powershell
python -B checks/frontier.py --rate 5/16
~~~

导出到 [动作表](results/channel_5_of_16.csv)。true_x0abc、coordinates 和 values 都按字符串读取，以保留前导零。条件概率列是有理数。只有编号和被交付的值进入实际消息，true_x0abc 和 class 仅供控制器查表与审计。

## 有限计算和参考数据

~~~powershell
python -B verify.py
~~~

环境见 [记录](results/environment.txt)。生成参考时使用 Python 3.13.5、NumPy 2.4.3、SciPy 1.17.1。运行时不要加 Python 的关闭断言选项。校验在本目录的临时子目录重新生成 12 张结果表，完成后逐项对照。JSON 浮点及数值曲线容许 $10^{-8}$ 绝对或相对误差，优化迭代次数不参与比较。动作表逐字检查。常规运行不覆盖参考数据。只有显式传入 --record 且全部计算完成，才重写参考结果。直接运行单个 checks 脚本会更新相应数据。

|入口|具体计算和材料|
|---|---|
|[model.py](checks/model.py)|两种 64 字表，14 个有方向的真切口、边缘、整数 Gram 恒等式、基和支撑。顶点搜索用浮点半空间算法，重构后检查整数条件。[结果](results/geometry.json)|
|[population.py](checks/population.py)|直接生成带原子质量的有限总体算子，求相关与能量平面、逐请求白化、同率与两率误差，改变两端部署配对。浮点谱计算用于核验例子。[结果](results/population.json)|
|[frontier.py](checks/frontier.py)|两种早答符号、65 档补齐率、两种主动策略的 260 个有理数通道。另用 52 个独立字权和 96 个不等式求 32 次数值对偶。[价格](results/curves.csv) · [对偶](results/active_dual.json)|
|[tree.py](checks/tree.py)|最大加法卷积验证深度 1 至 3 的 5480 个预算。七个预算分别检查全部 4096 个双物体输入。另查 5732 个递推节点及 21168 个写入与读出样本。[结果](results/finite_peak.json) · [门槛](results/thresholds.csv)|
|[context.py](checks/context.py)|对四种预算、两个题号和 64 个字检查公开格概率、私有序号和实际动作。134 个后验，636 次线性规划对照。八个混合整数问题用原始两项约束、真值约束、共用根后验与支撑上限求解。每次限时 25 秒。原始矩阵的零空间只用于合并被迫相等的支撑指示。数值计算与手写上界分开。[结果](results/context.json)|
|[menu.py](checks/menu.py)|63 种非空菜单、64 个日程样例、星形约束用有理数消元枚举 8008 个候选基，得到 28 个顶点。[结果](results/routing.json)|

以上证据不依赖预训练模型、真实传感器数据或随机种子。它们针对给定有限分布和已证明的解析公式。严格证明、数值特征值检验、线性与整数规划参考值的证据类型不同。

## Lean 4.34.0

工具链按 [lean-toolchain](lean-toolchain) 选择。要求已有编译好的 mathlib 和直接依赖，mathlib 修订为 5ed2965256430c3649e86755f9576b54eca72435。校验器寻找各包下的 .lake/build/lib/lean 目录。先读环境变量 MATHLIB_PACKAGES，再看项目的 .lake/packages，未找到时尝试本机已有的共享依赖目录。依赖目录只读。

~~~powershell
$env:MATHLIB_PACKAGES = '<path-to-mathlib-packages>'
python -B check_lean.py
python -B check_lean.py --resume Thresholds Fill
~~~

第一条 Python 命令从头编译所有模块并生成 [lean-verification.txt](lean-verification.txt)。第二条只检查指定模块和依赖，复用环境、当前源码、审计文本和依赖时间均匹配的缓存。每个模块使用两条 Lean 工作线程，警告按错误处理。单模块上限 240 秒，总编译上限 2400 秒。源文件、编译输出与公理日志分开，构建缓存位于 work/audit。依赖中仅允许 propext、Classical.choice、Quot.sound。具体形式化边界见 [Lean.md](Lean.md)。

## 论文和版面

~~~powershell
python -B paper/build.py
python -B paper/build.py --render
~~~

第一条生成 [论文](paper/main.pdf)。第二条是带逐页渲染的替代命令。源入口为 [main.tex](paper/main.tex)。本机使用 TeX Live 2026 的 pdfLaTeX、newtx、inconsolata、TikZ 与 Poppler 的 pdftoppm 26.11.0。脚本禁用 shell escape，等待引用稳定。图形是可编辑矢量。价格图的点对应 results/curves.csv 中 $\alpha=1$ 的 65 行。发行包不带本机依赖、缓存和预览图。
