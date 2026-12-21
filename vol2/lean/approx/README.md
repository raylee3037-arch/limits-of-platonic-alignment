# Volume II (Part II) · 近似正交对齐与谱 JEPA Lean 4 证明说明

[Volume II Monograph PDF (Part II)](../../paper/main.pdf) · [Lean 入口](Criterion.lean) · [证明审计](verification.txt) · [同谱分离](LawGap.lean) · [JEPA 判据](LocalOptima.lean)

**给出世界状态的概率、每个端点实际看得见什么、表征维数和误差标准，就能判定自由表征能否近似对齐。** 判定时可以把所有局部编码器消去。没有给定任务时，世界只决定哪些共同方向可行。给定正样本关系后，还能单独检验谱 JEPA 的总体最优解能否对齐。

最有用的区别可以用三个问题说明。

| 问题 | 决定答案的量 | 论文 |
|---|---|---|
| 指定一个世界目标，各端都能接近它吗？ | 目标在每一端的条件均值协方差。平均误差看平方根之和，最坏方向看最小特征值 | 第 4 页 |
| 允许自行选择共同目标，误差何时能趋于零？ | 对于平均误差，看各端观测投影的平均算子的前 $m$ 个特征值。若要所有端和所有方向都过关，端数有界时看第 $m$ 个 | 第 6 页 |
| 每端分别求到同一任务的最优表征后，还能一起对齐吗？ | 先求各端可见的正样本算子的最优子空间，再把这些子空间放回同一组世界事件里比较 | 第 11–13 页 |

## 先看同谱反例

三端观察同一个有限世界，每一端只能使用自己的观测。比较任意两端时，允许每条边各找一组表征。比较三端时，每一端只能选一次表征和一个正交矩阵，之后对两个邻居都用它。下表的误差均为每维均方误差，三条边取算术平均。

取三行 $n=3^q$ 列的网格，$q\ge 1$。两种观测安排在三个二分切口上都有相同的展开行 Gram 矩阵，三张归一化两两概率表也分别有完全相同的奇异值谱。每一对都没有非恒定的精确共同变量。

| 最小误差 | 同一输入供两个邻居使用 | 两个邻居分别使用独立输入 |
|---|---:|---:|
| 任一对单独优化 | $6/(n+2)$ | $6/(n+2)$ |
| 三对同时优化 | $6/(n+2)$ | $1+3/(n+2)$ |
| 三对同时优化，取 $n=729$ | $0.008208$ | $1.004104$ |
| 对同一白化世界目标的平均误差，取 $n=729$ | $0.002738$ | $0.368683$ |
| 固定同一正样本任务后，局部最优表征的三对误差极限 | $0$ | $4/3$ |

前四行和最后一行有不同的约束。前四行允许选择任意局部白化表征，精确公式适用于 $m=1,2$。最后一行要求每一端先满足给定的谱 JEPA 总体最优条件，取 $m=2$。第 13 页给出了这个任务的完整定义。

**差异来自同一端能否复用方向。** 设单条边的最大非恒定相关系数为 $\rho=(n-1)/(n+2)$。左边每一端都可以用行号的同一对正交对比函数，三条边同时达到 $\rho$。右边对任一标量单位方差输出，把它分别投影到两个独立输入上，得到 $u_i,v_i$。两投影正交，故

$$
\|u_i\|^2+\|v_i\|^2\le1,\qquad
\mathbb E[f_i f_{i+1}]
\le \frac{\rho}{2}(\|u_i\|^2+\|v_{i+1}\|^2).
$$

三式相加，平均相关性最多为 $\rho/2$。取两个输入的行对比函数相加后除以 $\sqrt2$ 恰好达到上界。即使允许任意非线性编码，也不能超过这个上界。两组见证都让三条边误差相等，所以在这里，最小化最大边误差也给出表中的三对最优值。

**与第一卷的关系。** 第一卷（Vol. I）研究张量子秩。这里研究同一事件上的二次误差，若保留实际各端间所有带标签的两两联合表，就已经能算出任意局部函数之间的内积。两组观测的每张表可各自通过置换对应，但同一端在两条边上要求的置换不一致。只保留奇异值会抹去这项区别。自由共同目标也可限制在各端可见函数空间之和中，因而带标签的两两表仍然充分。若另指定语义目标，就还需它与各端的对应关系。

## 近似的含义

选取有限状态 $s\in S$，概率 $p_s>0$ 且总和为 1。各端观测 $X_i=v_i(s)$ 都是确定函数。没有额外扰动、通信或外加共享随机数。端点 $i$ 输出 $F_i(s)=Q_i f_i(X_i)$，其中 $Q_i\in O(m)$ 对所有事件和所有邻居固定，允许反射。要求 $\mathbb E F_i=0$ 且 $\mathbb E F_iF_i^\top=I_m$，排除常数和缩小尺度造成的虚假对齐。先检查

$$
1\le m\le \min_i(|\operatorname{supp} X_i|-1).
$$

局部函数可自由选择时，$Q_i$ 能吸收到 $f_i$ 中。已经训练好的两份输出只能旋转时，应使用 [Fixed.lean](Fixed.lean) 的固定表征公式。给定每维均方根误差上限 $r$ 时，下列均方误差预算用 $r^2$。所有期望均在总体上计算，允许罕见事件有较大误差。

仅有集合的连接关系不足以定量。四个状态 $00,01,10,11$ 分别具有概率 $(1-u,u,u,1-u)/2$，其中 $0<u\le1/2$。每端读取一位，观测映射、支持和连通分量完全不变。白化标量只能取一对正负号，最小均方误差却是 $4u$。取零误差时，003 的连通分量计数重新成为充要条件。

## 固定容差下的充要条件

### 两端只需一张归一化表

令 $M_{xy}=p_{xy}/\sqrt{p_X(x)p_Y(y)}$。从它的奇异值中恰好去掉一个对应常数的 1，余下按降序记作 $\rho_j$，零值保留。两个判据分别为

$$
D_{\rm mean}=2\left(1-\frac1m\sum_{j=1}^m\rho_j\right)\le\varepsilon,\qquad
D_{\rm dir}=2(1-\rho_m)\le\varepsilon.
$$

第一个控制 $\mathbb E\|F_1-F_2\|^2/m$。第二个控制任意单位向量 $a$ 上 $\mathbb E[(a^\top(F_1-F_2))^2]$ 的最大值。同一组奇异向量同时达到两个最优值。若 100 个相关系数里前 99 个为 1，最后一个为 0，这两个误差分别是 0.02 和 2。算子的经典依据见 [Calmon 等，定理 1](https://arxiv.org/pdf/1704.00820#page=9)。

### 多端必须检验同一个目标

在零均值世界函数空间 $L^2_0(S,p)$ 上令 $P_i z=\mathbb E[z\mid X_i]$。这是在每个相同标签内按概率求平均的正交投影。取一个零均值、白化的 $m$ 维世界目标 $H$，将其各坐标按列排列，记

$$
C_i(H)=\operatorname{Cov}(\mathbb E[H\mid X_i])=H^*P_iH.
$$

端点 $i$ 对该目标的所能达到的平均误差下限和最坏方向误差下限为

$$
d_i(H)=2-\frac{2}{m}\operatorname{tr}\sqrt{C_i(H)},\qquad
w_i(H)=2\left(1-\sqrt{\lambda_{\min}(C_i(H))}\right).
$$

对任意给定的两组上限 $\varepsilon_i,\eta_i$，多端同时可行当且仅当存在**同一个** $H$，对每一端都满足 $d_i(H)\le\varepsilon_i$ 和 $w_i(H)\le\eta_i$。若目标由任务规定，直接代入。若只关心其中一种误差，另一个条件可省去。

证明只需把 $P_i H$ 作薄奇异值分解 $U\Sigma V^\top$。取局部白化框架 $UV^\top$，秩不足时在可见空间内补齐正交列。此时交叉矩阵为 $V\Sigma V^\top$，迹达到最大，最弱方向也达到其上界。只使用条件均值而不白化时，误差为 $\delta_i=1-\operatorname{tr}(C_i)/m$，满足 $\delta_i\le d_i\le2\delta_i$。

### 三端以上直接比较每一对

令 $K\ge2$。每一端只选一个表征。记 $D_{\rm pairs}$ 为所有无序对每维均方误差的最小平均值。任取 $m$ 列零均值世界函数 $Z$，不要求白化。则

$$
D_{\rm pairs}\le\varepsilon
\iff
\exists Z,\quad
2\sum_i\|P_iZ\|_*-\|Z\|_F^2
\ge K^2m-\frac{K(K-1)m}{2}\varepsilon.
$$

这里 $\|\cdot\|_*$ 是奇异值之和，$\|\cdot\|_F^2$ 使用概率内积。把 $\sum_{i<j}\|F_i-F_j\|_F^2$ 展开为 $K^2m-\|\sum_i F_i\|_F^2$，对后一项配方，再对每个端点分别求最大迹即可。这是精确的存在性判据，仍须做全局优化。若每条边有自己的阈值，见论文第 5 页带秩约束的块矩阵判据。标量目标与 [Network Maximal Correlation](https://arxiv.org/abs/1606.04789) 有直接对应。

## 哪些世界允许误差趋于零

令 $\bar P=K^{-1}\sum_iP_i$ 在零均值空间上的特征值为 $\lambda_1\ge\lambda_2\ge\cdots$。取 $d=1-\frac1m\sum_{j\le m}\lambda_j$，$D_{\rm target}=\min_H K^{-1}\sum_i d_i(H)$。则

$$
d\le D_{\rm target}\le2d,\qquad
d\le \frac{K-1}{2K}D_{\rm pairs}\le2d.
$$

因此沿任意一列可行的有限问题，即使端数和维数一起增长，**最佳平均对齐误差趋于零，当且仅当前 $m$ 个特征值的平均趋于 1**。这一谱量来自多集合典型相关分析中的公共目标最小二乘问题，参见 [Kettenring，1971](https://doi.org/10.1093/biomet/58.3.433)。若 $d$ 和 $2d$ 跨过某个固定容差，上述界本身无法判定该容差，需要前面的精确条件。

若要求每端和每个线性方向都合格，写 $D_{\rm all}=\min_H\max_i w_i(H)$。由半正定性和极小极大原理，

$$
1-\lambda_m\le D_{\rm all}\le 2K(1-\lambda_m).
$$

端数有界时，一致误差趋零等价于 $\lambda_m\to1$。端数增长时，很多相同端点可以掩盖一个完全独立的端点。此时仍应检验每个 $C_i(H)$ 的最小特征值。

## 回到柏拉图表征和 JEPA

[Balestriero 与 LeCun，第 2.1 节](https://arxiv.org/pdf/2610.39302#page=3) 在单射渲染、共享正样本关系、总体最优且最优解模正交变换唯一时得到对齐。这里允许模态合并世界状态。讨论限定在恒等预测器、均方误差和严格白化的谱模型。

**给定正样本任务以后，可对任意一组总体最优解作精确判断。** 把对称正样本分布 $\pi(s,t)$ 分别按各端标签合并得到 $\pi_i$，其边缘为 $p_i$。在去掉常数方向的空间中，取 $D_{p_i}^{-1/2}\pi_iD_{p_i}^{-1/2}$ 的前 $m$ 维子空间。把正交基按概率反加权并拉回世界事件，记成 $U_i$。若局部截断处有严格谱隙，则每个总体最优解只是更换该空间的基。对同一白化目标 $H$，同时可行的充要条件是

$$
\|H^*U_i\|_*\ge m(1-\varepsilon_i/2)\qquad\text{对所有 }i.
$$

如有截断重根，要区分存在某组最优解和每组最优解都合格。若另给出完整世界任务的首选方向 $H_\star$，在其谱隙 $\gamma>0$、中心谱宽 $R$ 下，设 $\delta_i=1-\operatorname{tr}C_i(H_\star)/m$，则最小局部任务损失超过世界最优的量介于 $2\gamma\delta_i$ 与 $2R\delta_i$。任一局部最优解旋转到 $H_\star$ 的最小误差介于 $d_i(H_\star)$ 与 $2R\delta_i/\gamma$。这些量不依赖训练算法。

**同一任务也会出现分离。** 论文第 13 页令正样本图的边权由第一条世界记录是否同行和第三条记录是否同行决定，权重为 3 比 1。两种观测安排共用同一张图。$n\ge9$ 时每个局部最优平面都唯一，第一组的三端误差为 $2-2\rho$，第二组为 $2-2\rho/3$。$n=3$ 时第二端改选了另一个平面，两组误差恰好同为 $26/15$。[逐端记录](task.csv) 保留了这一对照。选这张图是为了区分任务与观测的作用，前面的自由表征判据不需要这张图。

**极小误差未必保留语义。** 第 14 页只有一个不变的连续世界。$\theta$ 在圆周均匀分布，两端观察 $\cos\theta$ 和 $\cos(\theta-\alpha)$，其中 $\alpha/\pi$ 为无理数。两次反射合成无理旋转，故不存在非恒定的精确共同特征。但第 $k$ 阶切比雪夫多项式给出相关性 $|\cos(k\alpha)|$，可任意接近 1。取 $\alpha=\pi(\sqrt5-1)/2$，允许到 144 阶，自由误差可低至 $0.00009519$，此时最优方向和原始第一谐波正交。若必须保留第一谐波，第二端的误差下限仍为 $1.27525$。这说明在机器学习中，任务方向或函数类别直接影响对齐分数的意义。

## 证明与复核

[审计记录](verification.txt) 覆盖 34 个新增模块的 250 条命名定理与引理，以及从第一卷与第二卷上篇（`exact/`）取用的 4 个模块的 33 条支撑结果。新增声明都在 `Approx` 命名空间下。Lean 4.34.0，mathlib 版本固定在 [lakefile.toml](lakefile.toml)。用 `-DwarningAsError=true` 编译，逐条检查 `#print axioms`，只允许 `propext`、`Classical.choice`、`Quot.sound`。

| 需要核对的结论 | 源文件和声明 |
|---|---|
| 两端平均、最坏方向以及维数条件 | [Criterion.lean](Criterion.lean) 的 `pair_thresholds`，[Directional.lean](Directional.lean) 的 `both_attained` |
| 条件均值协方差、目标可见性、同时达到两种最小误差 | [Conditional.lean](Conditional.lean) 的 `conditional_gram`，[Star.lean](Star.lean) 的 `star_iff` 和 `star_components`，[Readouts.lean](Readouts.lean) 的 `target_both` 和 `star_both_iff` |
| 三对及更多端点的精确平均预算 | [Together.lean](Together.lean) 的 `together_iff` |
| 谱亏损的两侧界和趋零等价 | [Criterion.lean](Criterion.lean) 的 `spectral_windows`，[LimitTest.lean](LimitTest.lean) 的 `vanishing_iff` |
| 同谱、任意接近的两两误差和严格分离的三端误差 | [LawGap.lean](LawGap.lean) 的 `grid_separation` 和 `arbitrarily_close`，[Criterion.lean](Criterion.lean) 的 `grid_729` |
| 正样本任务、局部最优解和固定目标 | [PositivePairs.lean](PositivePairs.lean) 的 `positive_cost_eq`，[LocalOptima.lean](LocalOptima.lean) 的 `population_window`、`Compressed.optimum_iff` 和 `optima_star_iff` |

Lean 的 `err` 是总平方误差的期望。论文以每维均方误差 $\varepsilon$ 计价。两端总预算是 $m\varepsilon$，共同目标总预算是 $Km\varepsilon$，无序对总预算是 $K(K-1)m\varepsilon/2$。方向误差直接使用 $\varepsilon$。`scatterRisk` 把无序对总误差除以 $K^2m$，所以对应 $(K-1)D_{\rm pairs}/(2K)$。

**证明边界。** 网格族的同谱分离在 Lean 中证明了标量情形，未枚举 $n=729$ 的世界。任务定理接受满足所列关系的正交特征分解。分离向多维的推广、按边给阈值的块矩阵条件、带标签表充分性、谱界的加强与一致误差渐近式、重根的讨论、同一任务下两个网格世界的具体算例、循环族与连续圆周例子均在论文中给出数学推导。数值脚本复核其中的具体例子。没有在真实模态或实际训练算法上作实验。

### 在本机复核

在本目录内运行。首条命令会从头编译项目源码，使用现有的 mathlib 与其依赖的编译缓存。此次审计先完整编译首批源码，增补两模块后对新文件和受影响的入口重编，沿用其余源码完全相同的审计记录。

```powershell
python -B check.py
python -B examples.py
python -B jepa.py
python -B paper/build.py
```

- [check.py](check.py) 默认优先读本地 `.lake/packages`，也可用 `ORGANIZATION_PACKAGES` 指定依赖目录。本机复用了 `<path-to-mathlib-packages>`。在新环境安装匹配版本的 Lean 后，先运行 `lake update` 和 `lake exe cache get`。`--resume` 仅供可信的本机增量审计。
- [examples.py](examples.py) 使用 Python 3.10 以上和 NumPy、SciPy，遍历 $3\times3$ 网格及六个循环例子，核对同谱构造、白化与误差，输出 [worlds.csv](worlds.csv) 和 [modes.csv](modes.csv)。圆周例子还用 1024 个等距角度做了有限阶正交检验。
- [jepa.py](jepa.py) 用 NumPy 从全部事件累加条件频数，计算压缩后的正样本算子与局部最优平面，再次逐事件核对旋转误差，输出 [task.csv](task.csv)。两个网格分别有 91,125 和 26,198,073 个事件。没有抽样。
- [Volume II 论文源码](../../paper/main.tex) 使用 pdfLaTeX。成品已含全部矢量图，重新排版无需生成图。需要改图时运行 [../../paper/figures_approx.py](../../paper/figures_approx.py)。
