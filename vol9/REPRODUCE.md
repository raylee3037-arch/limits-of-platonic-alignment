# Volume IX 复验入口

项目内执行。已经包含 PDF、可编辑英文 LaTeX、中文推导、Lean 源码和五组复算参考表。模型是已指定的有限概率表，不需要网络、GPU、动作采集或训练数据。

## 复算数值

在项目根目录运行下列命令。使用 Python 3.13.5 与 NumPy 2.4.3 产生参考数据。运行时会把 BLAS 线程数限制为一。不要使用 Python 优化模式，它会禁止断言。

```powershell
python -B verify.py
```

默认逐项对比 [results](results) 已附的 JSON。不同种类的断言在各自的校验代码里。整数和有理数等式直接比较，浮点复算按脚本中的容差检查。只有显式传入 `--record` 才会更新参考表。

|入口|实际检验的内容|
|---|---|
|[archive](checks/archive.py)|四点原始概率的七种切口、16 字和 32 字分区、循环核、跨份后验和非对称物体的完整训练算子。|
|[disclosure](checks/disclosure.py)|信息有噪声时三个候选的加权名单。用有理数枚举 1,024 种配置，比较直接条件表与加权公式，并核对第三项披露概率从 0 到 1 的五个取值。|
|[temporal](checks/temporal.py)|四状态原始表、自由联合等权、门控分差、弱写入、公开配对谱、群加法通道的真实增益与全体非对角项、共线紧支撑条件。|
|[prices](checks/prices.py)|100 个随机写入的奇异值证书、八组揭示或私存排程、四相估计、48 个两切片样本、多项式可达数、200 个随机写入的新增能量恒等式和直径界。|
|[critical](checks/critical.py)|用原概率和实际私有记录构造三路临界解，核对六种设置、2,048 对随机正交标架及 258 个可行和两个不可行的 Schur 条件。抽样最小值不充当全局最优证明。|

种子依次使用 15001 至 15008，具体用途见各函数。无拟合过程、样本分割或外部下载。详见 [环境记录](results/environment.txt)。

## 复验 Lean

项目的 [lean-toolchain](lean-toolchain) 锁定 Lean 4.34.0。需要与之配套的预编译 mathlib 及依赖。mathlib Git 版本为 `5ed2965256430c3649e86755f9576b54eca72435`。脚本按环境变量、项目内预编译包目录、本机共享只读路径的顺序取库。版本不符会停止，不会拉取依赖。跨机器复现时可将环境变量指向已有的 `.lake/packages`，其中含 `mathlib` 等包的源码和 `.lake/build/lib/lean`。

```powershell
python -B check_lean.py
```

脚本将临时文件、带依赖查询的副本、目标文件和诊断写入 `vol9/` 下的临时目录 `tmp` 与 `work`。逐模块运行 Lean，指定 `-j2 -DwarningAsError=true`。每个模块最多 240 秒，总编译预算 40 分钟。默认完全重编。可选命令如下。

```powershell
python -B check_lean.py --resume Joint Critical Supply Partial
```

指定目标时递归检查其依赖，不覆盖完整的 [lean-verification.txt](lean-verification.txt)。加 `--resume` 后只复用通过版本、内容和依赖时间检查的缓存。完整证明范围见 [Lean.md](Lean.md)。

## 构建论文

需要带 newtx、inconsolata、amsmath、TikZ、microtype、titlesec、booktabs、caption、hyperref 等包的 pdfLaTeX。参考构建为 TeX Live 2026。全部图由 LaTeX 中的 TikZ 绘制。

```powershell
python -B paper/build.py
```

脚本禁用 shell escape，自动重复编译直到标签与书签稳定，完成后写入 [论文](paper/main.pdf)。加 `--render` 需要 Poppler 的 `pdftoppm`，逐页写到 `tmp/pdfs`。源码从 [main.tex](paper/main.tex) 进入。正文至第 8 页，第 9–28 页是数学证明，第 29 页是验证范围，第 30 页是参考文献。
