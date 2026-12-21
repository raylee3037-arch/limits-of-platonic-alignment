# 从柏拉图对齐到预测学习 · From Platonic Alignment to Predictive Learning

[中文起点](#先看一只灰老鼠) · [JEPA 研究者](#jepa-研究者) · [机器学习工程师](#机器学习工程师) · [语言模型](#怎样把问题带到语言模型)  
[English](#start-with-a-grey-rat) · [JEPA researchers](#jepa-researchers) · [ML engineers](#ml-engineers) · [Language models](#taking-the-question-to-language-models)  
[Ten volumes](README.md) · [LLM reading guide](LLM_READING_GUIDE.md) · [Reproduction](REPRODUCE.md)

## 先看一只灰老鼠

同一只灰老鼠，按颜色更像灰大象，按体型更像小苹果。两个模型都答对了。**能否只校准一次，就把一个模型在两道题上的表征都交给另一个模型用？**

先看[卷 VIII 第 2–3 页的图 1 和式 (1.2)](vol8/paper/main.pdf)，再看第 11 页的三物体实验和第 24 页的三个检验。读完下面的例子就可以选路线。

| 你想获得的能力 | 从哪开始 | 第一遍可以跳过 |
| --- | --- | --- |
| 给改过正样本或预测头的 JEPA 重新推导保证 | [研究者路线](#jepa-研究者) | 物理数据清洗、编码率常数、优化器步长证明 |
| 判断一次漂亮的对齐结果究竟说明什么 | [工程师路线](#机器学习工程师) | 算子极值证明、群构造、Lean 实现 |
| 研究文本模型的预测等价与隐藏几何 | 任选一条路线，再做[语言模型练习](#怎样把问题带到语言模型) | 张量渐近指数、控制器调度 |
| 遇到一个具体反例或证据问题 | [按问题回查十卷](#按问题回查十卷) | 无关卷次 |

### 先做一个六行反例

按苹果、大象、老鼠排列三种等概率物体。取[卷 VIII §3 的两个标量对比](vol8/paper/sections/cues.tex)，把同类物体编码为同一个数。两列都已去均值，均方为 1。

$$
c=\frac{1}{\sqrt 2}(2,-1,-1)^\top,\qquad
s=\frac{1}{\sqrt 2}(1,-2,1)^\top .
$$

模型 A 在颜色题输出 $c$，在体型题输出 $s$。模型 B 输出 $c$ 和 $-s$。把两道题的结果**按行**接起来。

$$
F_A=\begin{bmatrix}c\\s\end{bmatrix},\qquad
F_B=\begin{bmatrix}c\\-s\end{bmatrix}.
$$

每道题内部，两模型的距离、内积和排序完全一样。但在一维，正交校准只有 $+1$ 和 $-1$ 两种。颜色要求前者，体型要求后者。看老鼠这一个物体就能发现问题。它在两道题上的输出乘积，在 A 中是 $-1/2$，在 B 中是 $+1/2$。任何共同符号都保持这个乘积。

这一步把三件事拆开了。

- **测量**可以随问题改变。固定距离表无法同时实现相反的严格排序，选择不同特征来测量却可以。
- **校准**要求同一对已训练模型在所有问题、时刻和环境上共用一个正交变换，允许反射。重新训练后可以重新选矩阵。
- **忠实性**还要对照事先指定的目标。两个模型若都只编码时钟，也可能彼此完美对齐。

再想一步。原物体已经移走，只公开了颜色，明天要问体型。在灰色这一格里，大象和老鼠必须分开。私下留一个二值索引就够，红色那一格不用区分。峰值需要两个状态，平均条件熵是 $2/3$ 比特。这是给定公开颜色、均匀物体和精确回答要求下的计算。若要保证训练器也选中颜色，还需做[卷 VIII §4](vol8/paper/sections/same.tex)的训练检验。

像这样，暂时不让当前训练器看到某个区别，却让控制器保留它供以后使用，书中称为**悬置**。这里“公开”指训练器可见，“私有”指只有控制器可用。若一次等待或某个日志字段泄露了区别，也要算进公开记录。

### 为什么训练会在意这一步

JEPA（联合嵌入预测架构）在表征空间里做预测。在本书常用的有限模型里，取一对相关观测 $X,X'$，称为一对**正样本**。编码器 $f$ 产生向量，预测头 $g$ 用前一个向量预测后一个向量。最简单的一类目标是

$$
\mathbb E\|g(f(X))-f(X')\|^2 .
$$

- **配对规则决定要预测什么。** 如果正样本总保留颜色、随机改变体型，颜色就容易预测。若日志中的批次号也总保持不变，它同样可能获胜。
- **硬白化限制平凡解。** 要求输出均值为零、协方差为单位阵，排除所有输入都输出同一常数的办法。它仍然允许模型选中批次号。
- **总体最优解**在指定的真实配对分布和允许的模型类上把期望损失降到最小。一次训练得到的检查点只提供一个样本。若接近最小值的模型也必须对齐，还要检验稳定性。
- **读出**指从可见记录计算所需输出的规则。只要两个可见记录完全相同，确定性读出就必须给出同一个结果。

### 全书共同的判据

约定每行是一个匹配事件 $e$，列是坐标。事件要包含问题、时间以及影响读数的随机结果。两份同宽输出在同一行序、同一评测尺度下满足

$$
\exists Q\in O(m),\ FQ=G
\quad\Longleftrightarrow\quad
FF^\top=GG^\top .
$$

正向只需消去 $QQ^\top$。反向想一想，若两边的行内积表相等，任何一组系数形成的行线性组合就有相同的长度。于是对应行之间的映射在行张成的空间上定义良好且保长，再补齐两边的正交基即可。即使列不满秩也成立。[卷 II §2](vol2/paper/sections/02_exact_criteria.tex)

把颜色与体型分开测，只检查了两个对角块。遗漏的正是 $cs^\top$ 和 $sc^\top$。如果担心两卷的 Gram 结论矛盾，先看清下标。[卷 I §1](vol1/paper/sections/01_intro.tex)匹配的是系数张量各端展平后的局部 Gram。它和全部切口谱、平方坐标的两两边缘一起，仍可能漏掉多端局部线性提取能力。同一组摘要对应实数子秩 64 和 3。这里检查的是**指定输出在全部匹配事件上的内积表**。前者的 64 和 3 不能当作可读物理变量数。

---

## JEPA 研究者

先读[六行反例](#先做一个六行反例)与[共同判据](#全书共同的判据)，再从训练律推出所有最优解，最后试做[迁移题](#一道带解答的迁移题)。先备好条件期望、加权内积、正交投影和对称矩阵的极值原理。若只熟悉矩阵，把每个有限状态上的标量函数写成一列，内积取 $\langle f,g\rangle=\sum_x p(x)f(x)g(x)$ 即可。

### 研究步骤一　先确定谁能看到什么

读[卷 II §4](vol2/paper/sections/04_approx_criteria.tex)、[§6](vol2/paper/sections/06_spectral_jepa.tex)与[卷 V §1](vol5/paper/sections/01_problem.tex)。

给每个学习者写两张表。第一张列出部署事件 $e$ 和实际可见的历史 $x_i(e)$。第二张写本端的正样本联合律 $\pi_i(x,x')$。评测者能配对两端，不代表训练器能读取配对编号。训练分布与评测权重也可以不同。

指定目标 $h$ 时，先计算 $P_i h=\mathbb E[h\mid x_i]$。在平方损失下，不受限的本地读出达到的最小误差是 $\|h-P_i h\|^2$，因为余项与一切可读函数正交。精确可读要求同一历史格内的目标恒定。另加白化、有限宽度或共享参数后，还要检验约束。多端投影的平均值能给出界，不能把它的特征值计数当作任意多端误差定义下的精确答案。

现在把问题从“能读到”推进到“训练必选”。记 $\mathcal F_i$ 为第 $i$ 端全体总体最优解在部署事件上的输出集合，各集合必须非空。至少两端、同宽时，要求

$$
\begin{gathered}
\forall (F_i)_i\in\prod_i\mathcal F_i,\quad \exists (Q_i)_i,\\
\forall e,i,j,\quad F_i(e)Q_i=F_j(e)Q_j .
\end{gathered}
$$

**自己补一步证明。** 为什么只需检查所有端、所有最优输出产生的事件 Gram 的并集恰含一个元素？跨端由共同判据给出。同一端的两个最优解可以各自与另一端的同一个最优解比较。若还要求目标 $H$，就要把这个唯一元素指定成 $HH^\top$。固定正容差下，多端分别找最优两两矩阵可能无法同时满足所有边，见[卷 V §4](vol5/paper/sections/04_joint.tex)。

<details>
<summary>如果只有观测数据，怎么区分世界中不存在和观测者不知道？</summary>

做一个[卷 IV §2](vol4/paper/sections/02_passive_decision.tex)的判定练习。让观测者只看到两个独立的公平符号 $X_1,X_2$，要求用一个标量恢复事先指定的物理量 $Z$。三个候选世界分别规定 $Z=X_1$、$Z=X_2$、$Z$ 独立于两者且同样公平。三个世界给出完全相同的可见联合分布。前两个世界各自有解，第三个没有。无限多被动样本也无法从这张表判断存在性。

若物理先验排除了第三个世界，现在能断定一定有解。但同一个标量输出即使允许在不同世界各自选一个符号，也无法既等于 $X_1$ 又等于 $\pm X_2$。下一次校准若能在 $X_1\ne X_2$ 时观测到准确的 $Z$，一次就能区分剩余两个世界。这一步增加的是可识别性。

</details>

### 研究步骤二　从损失推回最优解集合

从[卷 V §2](vol5/paper/sections/02_identity.tex)的共享编码器、恒等预测头、平方损失、硬白化开始。记 $J=(\pi+\pi^\top)/2$，$D=\mathrm{diag}(J\mathbf 1)$，只保留正质量历史。令 $U=D^{1/2}f$，在去常数空间上定义 $T=D^{-1/2}JD^{-1/2}$。展开平方得到

$$
\ell(f)=2-\frac{2}{m}\operatorname{tr}(U^\top T U),\qquad U^\top U=I_m .
$$

在特征基中，迹就是每个特征值乘上相应方向分到的投影权重再求和。权重在 0 与 1 之间，总和为 $m$。所以要填满截断值以上的空间，并保留所有截断并列的合法选择。部署选择矩阵 $\Pi$ 把历史映回事件行，实际要比较的是

$$
K=(\Pi D^{-1/2})UU^\top(\Pi D^{-1/2})^\top .
$$

如果截断处有多种选择，先检查这些自由度能否被部署行看见。若各端各自都有谱隙，仍须比较不同端的 $K$。相同谱隙不保证同一平面。若一个部署历史在训练中没有质量且输出可随意修改，改变该行长度就构成反例。

**亲手推一次[卷 V §5](vol5/paper/sections/05_phase.tex)。** 令 $Z,A$ 独立均匀取值于模 3 的整数，$Y=Z+A$。第一端读 $Z$，第二端先只读 $Y$。在固定相位 $A$ 下两个三角形只差旋转，混合后 $Y$ 与 $Z$ 独立。现在让第二端也读过去的 $A$，训练正样本以概率 $\rho$ 固定 $Z$ 重抽 $A$，否则保持原状。

在九个等概率历史上，转移算子是 $(1-\rho)I+\rho P_Z$。去常数后，$Z$ 的两个对比方向得分为 1，余下六个方向得分为 $1-\rho$。宽度取 2 时，$\rho=0$ 只保证存在正确解，$\rho>0$ 才迫使全部最优解选同一平面。用该节的超额损失 $\eta$，若要最坏合并误差最多 $0.1$，代入反函数得到 $\eta/\rho\le 1-0.9^2=0.19$。这给了检查新配对方案的尺度。

### 研究步骤三　换预测头后重算近优解

读[卷 V §6](vol5/paper/sections/06_learned.tex)和[卷 VI §1–2](vol6/paper/sections/response.tex)。设上下文为 $u=(x,a)$，预测头只能看到 $(f(x),a)$。给定 $u$，独立抽两个未来 $Y,Y'$。记 $\mu_f(u)=\mathbb E[f(Y)\mid u]$。条件方差分解给出

$$
\begin{aligned}
m\mathcal L&=\tfrac12\mathbb E\|f(Y)-f(Y')\|^2\\
&\quad+\mathbb E\|\mu_f(u)-g(f(x),a)\|^2 .
\end{aligned}
$$

第一项给出理想预测器能达到的下界。第二项要求输入相同的预测头给出相同的条件均值。若两个上下文的表示越来越接近，预测器却允许越来越陡，这个条件在极限点可能失效。

因此要分别求出能达到最优值的输出，以及超额损失趋于零时所有可能的输出极限。卷 VI 在有限评测表上的做法是先检查某个正容差内的输出有界，再检查各端近优 Gram 的聚点是否合并为同一个点。也可对最优值加入有界 Gram 测量，比较左右导数并保留尺度检查。**再问训练算法会到哪里**，才读[卷 VI §7](vol6/paper/sections/optimization.tex)、[§10](vol6/paper/sections/masking_addendum.tex)和[结语](vol6/paper/sections/closing.tex)。若改成有限 Lipschitz 预测头或软白化，分别回到[卷 V §7](vol5/paper/sections/07_stability.tex)或[§9](vol5/paper/sections/09_soft_covariance.tex)。

### 研究步骤四　把交付策略放到训练之前

先读[中场杂谈](INTERLUDE.md)，再读[卷 VII §2 的行为检验与训练检验](vol7/paper/sections/flow.tex)。

设当前目标的正交列为 $H$，公开记录可读的中心化函数空间为 $V$，投影为 $P_V$。在有限、自伴、半正定的配对算子 $T$ 下，采用该节的硬白化和三类预测头，逐项检查

$$
H\subseteq V,\qquad P_V(TH-H(H^*TH))=0,
$$

$$
\sup_{v\in V\ominus H,\ \|v\|=1}\langle v,Tv\rangle
<\lambda_{\min}(H^*TH).
$$

第一项保证目标能读。第二项保证压缩算子不把目标推向别的可见方向，可以逐公开格检查残差的加权和。第三项保证竞争方向无法打平。这里 $H$ 也代表其列空间，星号使用概率加权内积。若 $T$ 有负特征值，平方会改变排序，三种预测头的结论需要分开重算。

再向未来看。若两段过去能接上同一个未来输入，却要求不同答案，它们的存活状态必须可区分。单次写入、相同后续输入域、固定公开格、自由解码时，列出每一段过去对所有后续问题的答案向量。一个格内不同答案向量的个数就是所需私有状态数，峰值取最拥挤的格。跨多个时刻还要证明下一状态能由当时保留的记录更新出来。

### 一道带解答的迁移题

下面是用卷 VII §2 演算的教学例子，只讨论给定的披露规则族。此处 $V$ 改指第二个符号。

两个独立公平符号 $U,V\in\{-1,1\}$ 分别以概率 $a=1/2,b=3/4$ 在正样本的另一端复制原值，否则各自独立重抽。现在要学 $U$，未来必须回答 $V$。每端点独立抛硬币 $M\sim\mathrm{Bernoulli}(r)$，与符号独立，$0<r<1$。训练器看 $(U,M,MV)$。控制器在 $M=0$ 时私存 $V$。用一个中心化、均方为 1 的标量、恒等预测和平方损失。

**问题**　$r$ 可以多大，才能迫使所有最优解都学 $U$？若两个端点共用同一枚公开硬币，哪里会出错？

<details>
<summary>展开推导，检查有没有漏掉非线性竞争方向</summary>

六种可见状态给五个中心化方向。令 $W=MV/\sqrt r$，$B=(M-r)/\sqrt{r(1-r)}$。完整正交基与配对特征值为

| 方向 | $U$ | $W$ | $UW$ | $B$ | $UB$ |
| --- | --- | --- | --- | --- | --- |
| 特征值 | $a$ | $rb$ | $arb$ | 0 | 0 |

例如 $\mathbb E[WW']=\mathbb E[MM']\mathbb E[VV']/r=r^2 b/r$。符号的独立与对称性使交叉项为零。只看 $U,W$ 两个候选无法证明全体最优性，补齐其余三个方向后才可以。

于是 $r<2/3$ 时只有 $\pm U$ 最优。等号时整个二维平面里的单位向量都能打平。对 $r<2/3$，设谱隙 $d=a-rb$、候选与 $U$ 的相关为 $t$。超额损失至少是 $2d(1-t^2)$，所以校准后均方误差 $2(1-|t|)\le\eta/d$，其中 $\eta$ 是超额损失上限。

峰值始终要两个私有状态，平均只需 $1-r$ 比特。逼近阈值能省平均存储，也会耗尽稳定裕量。若改用同一枚硬币，$B=B'$ 本身得分为 1，超过 $U$。此时仅更新 $rb$ 这一项会漏掉最强竞争者。

</details>

**继续推导。** 把公开硬币的两次独立投掷改为相关的两次投掷，边缘概率仍为 $r$，保持与符号过程独立。先写联合表，用 $\mathbb E[MM']$ 重算 $W$ 的得分，再查 $B$。独立和完全相同两个端点应复原上面的答案。[工程师路线给出了数值检查](#工程练习二)。

---

研究者可以直接进入[两条路线汇合](#两条路线汇合)，把判据用到写入后才到达的问题。

## 机器学习工程师

从[六行反例](#先做一个六行反例)出发，检查一份常见的实验报告。两个模型在十个任务上分别拟合校准矩阵，误差都很低。团队想复用同一个下游模块。你可以先用三次短实验决定这组证据够不够。基础工具只有 NumPy、矩阵乘法、SVD 和条件频数。

### 工程练习一

先猜六行反例在两道题各自校准、合并校准、只在颜色上校准再迁移时的误差。这里用正交 Procrustes 拟合。按行存样本，每坐标取平均。输入都是模型给出的原始读数。

```python
import numpy as np

c = np.array([[2.], [-1.], [-1.]])
s = np.array([[1.], [-2.], [1.]])
c, s = c / np.sqrt(2), s / np.sqrt(2)
A = np.vstack((c, s))
B = np.vstack((c, -s))

def fit(X, Y):
    u, _, vt = np.linalg.svd(X.T @ Y)
    return u @ vt

def mse(X, Y, Q):
    return np.mean((X @ Q - Y)**2)

for X, Y in [(c, c), (s, -s), (A, B)]:
    err = mse(X, Y, fit(X, Y))
    print(round(err, 6))
print(round(mse(s, -s, fit(c, c)), 6))
```

输出依次为 `0, 0, 2, 4`。合并后的相关为零，两个符号同样好。若颜色的评测权重为 $w$，选正号的代价为 $4(1-w)$，选负号为 $4w$。让颜色占 99%，最佳合并误差就降到 0.04，体型误差仍为 4。完整 Gram 是数学判据，实际拟合只需累计小矩阵 $X^\top Y$。有样本权重时改用 $X^\top D Y$ 并用同一权重评测。

**换成真实输出时**，把样本 ID、问题、时刻、个体和两端读数保存在同一行。先按独立对象或个体划分校准集和测试集。只在校准集拟合一次 $Q$，在测试集上同时报告合并误差、最坏组误差和逐组重拟合的诊断值。若校准集漏掉某些方向，$Q$ 在那些方向上可能不唯一。先检查秩和留出方向，再解释迁移失败。额外中心化、重缩放、重新白化都要作为独立协议报告。

### 工程练习二

现在反过来，从训练数据本身预测哪一个标量会赢。用上面[迁移题](#一道带解答的迁移题)的两种符号。下列代码直接枚举正样本概率，允许两个端点偶尔共用一次披露决定。`shared=0` 表示独立，`shared=1` 表示共用。

```python
import numpy as np

def sign_joint(a):
    base = np.ones((2, 2)) / 4
    return a*np.eye(2)/2 + (1-a)*base

def scores(r, shared):
    p = np.array([1-r, r])
    mask = (1-shared)*np.outer(p, p)
    mask += shared*np.diag(p)
    u = sign_joint(.5)
    v = sign_joint(.75)
    J = np.kron(np.kron(u, v), mask)
    ids = [0, 1, 0, 2, 3, 4, 3, 5]
    view = np.eye(6)[ids]
    joint = view.T @ J @ view
    d = np.sqrt(joint.sum(axis=1))
    base = np.outer(d, d)
    T = joint/base - base
    vals = np.linalg.eigvalsh(T)
    return vals[-2:][::-1]

cases = [(.5, 0), (2/3, 0)]
cases += [(.9, 0), (.5, 1)]
for r, shared in cases:
    top = scores(r, shared)
    print(np.round(top, 4))
```

`J` 的八行按 $(U,V,M)$ 的二进制顺序排列，掩码 $M$ 变化最快。`ids` 把 $M=0$ 时只差 $V$ 的行合并，例如第 0、2 行都进入公开格 0。用边缘概率向量各分量开方后的外积减去常数方向后，前两名的得分依次为 `(0.5, 0.375)`、`(0.5, 0.5)`、`(0.675, 0.5)`、`(1, 0.75)`。前两行从目标独占变成并列，第三行是另一个符号胜出，第四行是披露标记本身胜出。**方向的名称来自已知的联合表和上述基。** 面对未知数据，需把特征向量还原到事件上，检查它和目标或时钟的关系，仅看这两个数分不出谁赢。

<details>
<summary>自行推导一个中间值，再用代码核对</summary>

令 $\lambda$ 为 `shared`。两端同时公开的概率是 $r^2+\lambda r(1-r)$，所以 $W$ 得分 $b[r+\lambda(1-r)]$，$B$ 得分 $\lambda$，乘上 $U$ 的交互方向再乘 $a$。固定 $r=1/2$，第一次并列出现在 $\lambda=1/3$。把 `(.5, 1/3)` 加入 `cases`，前两项应同时为 0.5。两端各自的披露率从未改变，改变的是配对内的相关性。

</details>

### 工程练习三

从仓库根目录运行下面的 PowerShell 命令，使用装有 NumPy 的 Python 3.12 或兼容环境。其他终端可分别在两个标出的目录里执行对应的 `python` 命令。先预测每组输出中，看起来矛盾的两行能否同时为真。

```powershell
Push-Location vol5/lean/examples
python -B compare.py learned.json
Pop-Location

Push-Location vol10
python -B policy.py late 52 1
python -B policy.py late 62 1
Pop-Location
```

- [卷 V 的四状态输入](vol5/lean/examples/learned.json)给出 `all_optima_align = true`，同时 `all_vanishing_excess_sequences_align = false`。精确达到最优值的模型都对齐，仍可能有一列损失逼近最优、表征始终偏离的模型。读[预测器推导](vol5/paper/sections/06_learned.tex)时，找出输入碰撞如何限制条件均值。
- [卷 X 的控制器](vol10/policy.py)在 52 状态时，写入后随机选题的平均提前服务率为 $1/2$，但题 1 在两个公开格内的提前配额都是 0。62 状态时平均升到 $2/3$。给最后一条 Python 命令加上 `--word 3001`。对这个指定的四位取值，写入两个公开格的概率分别为 $1/3$ 和 $2/3$，一个格等待，另一个格提前答负。分清跨题平均、给定题与格、给定具体物体三种条件。把 52 状态的题号换成 0，两格配额都会变为 1。这解释了平均值为什么恰为一半。

### 回到自己的数据

| 观察 | 最有区分力的下一步 | 解释边界 |
| --- | --- | --- |
| 分任务都很好，换一个固定矩阵就差 | 固定匹配行，比较跨任务内积块和留出误差 | 先排除校准集秩不足和尺度不一致 |
| 多模态表现很好，怀疑都在读时间 | 保留个体、相位、相对时间等分层，在可交换的重复内打乱事件配对 | 若仍然很好，共同模板可能已足够。检查每层重复数 |
| 训练损失差不多，几何却漂移 | 对相同数据、同一目标开展独立训练，区分单次失配、跨种子分布与最坏情况 | 有限次训练不能枚举全体总体最优解 |
| 公开更多历史后当前目标变差 | 固定评测事件，分开改变可读字段和正样本配对，检查时间戳、缺席、动作日志 | 推理时删字段和重新训练改变的是不同对象 |

[卷 III §3，第 5–6 页](vol3/paper/main.pdf)给了一个实测参照。取 5 位留出受试者的 1,046 个负载确认步，去除个体、计划步态相位和相对时间模板。固定论文中的特征表，把一维误差容差设为 0.30。

| 参与的模态 | 最佳误差 | 通过 |
| --- | ---: | --- |
| 运动学与地面反作用力 | 0.1180 | 是 |
| 地面反作用力与肌电 | 0.2303 | 是 |
| 运动学与肌电 | 0.2814 | 是 |
| 三端共同 | 0.3120 | 否 |

各对允许重新选择方向，所以三对分别过关，三端仍可能失败。若已有三份固定输出且事件 Gram 精确相等，共同校准当然存在。

---

## 两条路线汇合

**把问题改成“写完记忆才知道用户要问哪一题”。** 先写下你的答案，随后按下面四步找出哪一个条件需要修改。

1. **画出时序。** 原物体何时被移走？写入者能看到题号吗？控制器存什么？训练器能看到决定、等待、旧答案中的哪些部分？[卷 VIII §6–7](vol8/paper/sections/early.tex)区分题目到达前后的写入，[卷 X §1](vol10/paper/sections/experiment.tex)列出每次探测的可见量。
2. **重算相对方向。** 若每题各自都能旋转，局部训练正确仍留下相对自由度。[卷 VIII §11](vol8/paper/sections/geometry.tex)把跨题联系写为 $Q_i u_e=Q_j u_e$。二维中只共享第一坐标时，沿第二坐标反射仍合法。再共享一个独立方向会怎样？两组变换在一组基上相等，故相等。
3. **改用同一协议计价。** [卷 IX §1](vol9/paper/sections/protocol.tex)的整批实验允许增长的联合输出宽度。[§2](vol9/paper/sections/history.tex)在固定三列、固定允许的正切换率、正的总误差容差、未来答案仍须无误恢复的实验中，每次公开两个随机坐标，再以概率 $\theta$ 公开第三个。两同谱世界的渐近私有成本分别为 4 和 $4+\theta$ 比特/件。取 $\theta=0$，再把容差改为零，价差从 0 变成 1。对照时把宽度、容差归一化和历史权限逐项写出。
4. **试图让两个学习者一起学偏。** [卷 X §2](vol10/paper/sections/rotation.tex)的四标签实验中，公开全物体、同一换题率时，两个最优解可以完全一致，却混入下一题的对比。在该卷规定的物理配对、同一信息接口、同类预测头、分题白化和 $p,q\in(0,1/64]$ 且 $p\ne q$ 下，改变换题率给出

$$
\frac{|p-q|}{24}\sqrt{\Xi}\le \min_{R\in O(3)}\|F_pR-F_q\|_{L^2}
\le \frac23\sqrt{\Xi}.
$$

这里 $\Xi$ 衡量已知当期探测条件、当前读数和可见历史后，另一标签的条件分布偏离均匀的程度。精确相等迫使 $\Xi=0$。当两率很近，下界很弱。换成不同历史接口、不同预测头或普通文本生成任务，先核对[附录 B](vol10/paper/sections/rates.tex)的适用条件。

**交给自己一道新题。** 同一段历史分别给两个接收端，各自看到一半。若合并日志，哪些条件分布会改变？先列每端观察不到的区别，再列合并后能恢复的区别。最后对照[卷 X §9](vol10/paper/sections/receivers.tex)中循环世界的 $4n+1$ 与 $5n$ 比特结果。只报消息总长度无法回答这道题。

### 一位过去的信息为什么值得保留

用一个练习理解[卷 IX §3](vol9/paper/sections/channels.tex)。过去 $A$ 和当前线索 $B$ 是独立的公平正负号，未来 $C=AB$。任取两项都独立，读者可以列出仅有的四种等概率三元组验证。于是只用 $A$ 或只用 $B$，预测 $C$ 的条件均值都是零。但 $\mathbb E[ABC]=1$。

固定公开记录为空，写入时尚不知道 $B$，也没有其他信息来源。存下 $A$ 的一位，见到 $B$ 就能恢复 $C$。若只能保留一个状态，同一个 $B$ 下两种过去要求相反的答案，精确恢复失败。这里用到的就是行为检验。再把 $B$ 固定，乘上它只会翻转符号或保持原样，物体间距离不变。**完美再激活一个通道仍不足以翻转相似性排序。**

要把它推广到多通道，先决定是否允许联合解码，是否要求每路固定增益，怎样计算串扰。[卷 IX §7](vol9/paper/sections/scope.tex)给出了允许联合读出、等权预测全部未来坐标时分离消失的对照。在需要弱增益通道的渐近指数时再追 ATG。需要按已有记录计价时再追[卷 VII §2 的 SAC 条件扩展](vol7/paper/sections/flow.tex)。

## 怎样把问题带到语言模型

以下是教学推演，帮助确定迁移需要的假设。十卷中的 JEPA 正样本定理没有直接给出 Transformer 隐层的唯一性。

### 从下一个词的概率能推出什么

固定同一词表、同一组有标号的前缀和同一输出位置。先研究无偏置、表示与输出头可分别变化的模型，令隐藏行组成 $H$，词表权重为 $W$，输出为 $\mathrm{softmax}(HW)$。对任意可逆矩阵 $A$，$(HA)(A^{-1}W)=HW$。拉长一个坐标仍可保持预测分布，欧氏距离却会变。

**试推一个充分条件。** 对每个前缀取相对参考词 0 的对数概率比，消去 softmax 的逐行常数。令 $\Delta W$ 的第 $j$ 列是 $w_j-w_0$，所有概率为正。若两个模型的预测分布相同，就有

$$
L_{ej}=\log\frac{p(j\mid e)}{p(0\mid e)},\qquad
L=H_1\Delta W_1=H_2\Delta W_2 .
$$

如果两者同宽 $m$ 且 $\operatorname{rank}L=m$，两个隐藏矩阵的列空间都等于 $L$ 的列空间，故 $H_2=H_1 A$，$A$ 可逆。若在同一正权重矩阵 $D$ 下又有 $H_i^\top D H_i=I$，代入便得到 $A^\top A=I$。这是关于该输出接口、该前缀集和该尺度的结论。

**找反例。** 令 $\Delta W$ 的最后一行全为零。此时可以改变隐藏表最后一列而不改变预测。若还要求白化，就在已有列的加权正交补中选两个不同的单位方向，前提是补空间维数至少为二。逐行归一化也不自动给出跨前缀的白化。真实模型若权重绑定、有偏置或比较中间层，还需证明允许的重参数化能被该架构实现。可接读 [Marconato 等，AISTATS 2025](https://proceedings.mlr.press/v258/marconato25a.html)。

### 一个可以实际区分的实验

把同一批对象分别放进颜色和体型提示。预先指定读数位置、层、分词对应和尺度。按对象留出，两个问题共享同一划分。先报告任务表现，再比较逐题校准与一次校准，最后检验对目标关系的忠实性。若任务正确而跨题块不同，证据指向所选层的相对几何。若校准相同却两者都答错，先查共同偏差。若两模型宽度不同，另行定义公共读出与拟合预算，原始同宽判据不再直接适用。

## 按问题回查十卷

点卷名打开排版好的 PDF。中栏列出推荐节次和起始页，点节号可查看该节的 LaTeX 源码。需要核对某一步时，先在 PDF 找公式，再沿源码中的标签查证明。

| 想继续推什么 | 优先读 | 何时需要细节 |
| --- | --- | --- |
| [I　两两摘要遗漏什么](vol1/paper/main.pdf) | [§1](vol1/paper/sections/01_intro.tex) 第 1 页，表 1 见第 2 页 | 证明子秩分离时读 §§2–5，研究算术张量几何（ATG）与 SAC（Simultaneous Adelic Comparison）时读 [§6](vol1/paper/sections/06_atg_sac.tex) |
| [II　读得到的共同方向](vol2/paper/main.pdf) | [§2](vol2/paper/sections/02_exact_criteria.tex) 第 3 页 · [§4](vol2/paper/sections/04_approx_criteria.tex) 第 8 页 · [§6](vol2/paper/sections/06_spectral_jepa.tex) 第 13 页 | 区分两端、三端及平均与最坏方向时回查 §4 |
| [III　换环境还能复用吗](vol3/paper/main.pdf) | [§3](vol3/paper/sections/03_gait.tex) 第 5 页 · [§4](vol3/paper/sections/04_reuse_theory.tex) 第 7 页 | 允许环境内白化与固定读出有不同权限，做有限样本推断再看 §7 |
| [IV　数据能否判定](vol4/paper/main.pdf) | [§2](vol4/paper/sections/02_passive_decision.tex) 第 3 页 · [§5](vol4/paper/sections/05_active_control.tex) 第 12 页 | 兼容世界都回答“有”仍未必有一套通用读出，干预前先查可行集交集 |
| [V　正样本如何选择几何](vol5/paper/main.pdf) | [§5](vol5/paper/sections/05_phase.tex) 第 10 页 · [§1](vol5/paper/sections/01_problem.tex) 第 2 页 · [§2](vol5/paper/sections/02_identity.tex) 第 4 页 · [§6](vol5/paper/sections/06_learned.tex) 第 12 页 | 改预测头、软白化或固定容差时读 §§3–4、7、9 |
| [VI　低损失会漂移吗](vol6/paper/main.pdf) | [§2](vol6/paper/sections/response.tex) 第 4 页 · [§7](vol6/paper/sections/optimization.tex) 第 21 页 · [§10](vol6/paper/sections/masking_addendum.tex) 第 34 页 | 要作优化轨迹断言才需读具体更新、势垒与步长界 |
| [VII　保留与交付](vol7/paper/main.pdf) | [§2](vol7/paper/sections/flow.tex) 第 4 页 · [§22](vol7/paper/sections/redraw.tex) 第 56 页 · [§25](vol7/paper/sections/limits.tex) 第 65 页 | 研究装置可达性、复位或延迟历史时读相应协议 |
| [VIII　关系换了怎么办](vol8/paper/main.pdf) | [§1](vol8/paper/sections/setting.tex) 第 2 页 · [§6](vol8/paper/sections/three.tex) 第 11 页 · [§11](vol8/paper/sections/geometry.tex) 第 20 页 · [§12](vol8/paper/sections/outlook.tex) 第 24 页 | 需要最小存储、提示价格或精确比较数时追对应附录 |
| [IX　历史与三端容量](vol9/paper/main.pdf) | [§1](vol9/paper/sections/protocol.tex) 第 2 页 · [§2](vol9/paper/sections/history.tex) 第 3 页 · [§7](vol9/paper/sections/scope.tex) 第 8 页 | 做过去、现在、未来的分离乘积读出才进入 [§§3–6](vol9/paper/sections/channels.tex)，同时检查自由联合解码对照 |
| [X　披露何时改变结果](vol10/paper/main.pdf) | [§1](vol10/paper/sections/experiment.tex) 第 2 页 · [§2](vol10/paper/sections/rotation.tex) 第 3 页 · [§3](vol10/paper/sections/control.tex) 第 4 页 · [§7](vol10/paper/sections/choice.tex) 第 8 页 · [§9](vol10/paper/sections/receivers.tex) 第 10 页 | 有提前服务或截止期才读 §§4–6、8 |

**读完的标准**　选一个自己要改的假设，写下新的可见输入、目标、误差和量词。指出旧证明第一处不能继续的等式，给出一张最小联合表或一组反例，再说明补上什么条件就能继续。若要声称有机器证明，按[复现指南](REPRODUCE.md)核对具体 Lean 声明与假设。纸笔推导、有限枚举、传感器实测各自承担不同的证据责任。

---

## Start with a grey rat

A grey rat resembles a grey elephant in colour and a small apple in size. Two models answer both questions correctly. **Can we calibrate them once and reuse the same downstream reader for both questions?**

Open [Volume VIII](vol8/paper/main.pdf) at Figure 1 and Eq. (1.2) on pp. 2–3. Look at the three-object experiment on p. 11, then the three tests on p. 24. This guide uses those tests to enter the ten volumes in a different order.

| What you want to learn | Path | Leave for a second pass |
| --- | --- | --- |
| Derive a guarantee after changing the pairs or prediction head | [JEPA researchers](#jepa-researchers) | Sensor preprocessing, coding constants, optimizer step bounds |
| Diagnose a convincing alignment result | [ML engineers](#ml-engineers) | Operator proofs, group constructions, Lean implementation |
| Relate next-token predictions to hidden geometry | Either path, then [language models](#taking-the-question-to-language-models) | Tensor asymptotics and scheduling |
| Locate a specific argument | [Index by question](#index-by-question) | Unrelated chapters |

### A six-row counterexample

In the order apple, elephant, rat, take three equally likely objects. Here are the scalar class contrasts from [VIII §3](vol8/paper/sections/cues.tex). Each has zero mean and unit mean square.

$$
c=\frac{1}{\sqrt 2}(2,-1,-1)^\top,\qquad
s=\frac{1}{\sqrt 2}(1,-2,1)^\top .
$$

Model A returns $c$ for colour and $s$ for size. Model B returns $c$ and $-s$. Stack the rows.

$$
F_A=\begin{bmatrix}c\\s\end{bmatrix},\qquad
F_B=\begin{bmatrix}c\\-s\end{bmatrix}.
$$

Within either question the two models give identical distances, inner products and rankings. In one dimension the only orthogonal changes are $+1$ and $-1$. Colour requires the former, size the latter. For the rat alone, the product of the two readings is $-1/2$ in A and $+1/2$ in B. A single sign preserves that product.

- **Measurement** can depend on the question. A fixed distance table cannot reverse a strict order. Selecting a different feature can.
- **Calibration** uses one orthogonal map per trained model across all questions, times and environments. Reflections are allowed. A fresh tuple of fits may need new maps.
- **Faithfulness** compares with a specified target. Two models that encode only a shared clock may agree perfectly.

Now release the object, publish only its colour and ask for size tomorrow. Within the grey cell, elephant and rat require distinct private states. The red cell needs no extra distinction. For this fixed public record and exact recovery, two private states suffice and the average conditional entropy is $2/3$ bit. To guarantee that training selects colour in the first place, see [VIII §4](vol8/paper/sections/same.tex).

The series calls this **suspension**. A distinction is withheld from current training but survives for a later question. Public means visible to the learner. Private means available only to the controller. A visible wait or a log field can disclose a distinction too.

### Why training cares

A joint-embedding predictive architecture (JEPA) predicts in representation space. In a common finite model in these volumes, draw two related observations $X,X'$ as a **positive pair**. An encoder $f$ produces vectors and a head $g$ predicts the second vector from the first. A simple objective is

$$
\mathbb E\|g(f(X))-f(X')\|^2 .
$$

- **Pairing determines the prediction problem.** If the pair keeps colour and randomizes size, colour is easy to predict. A batch ID that also persists can compete.
- **Hard whitening** requires zero mean and identity covariance. It rules out constant outputs but still permits the learner to select the batch ID.
- **Population optima** minimize expected loss under the stated pair distribution and model class. A trained checkpoint is one observed outcome. To cover solutions merely close to minimum loss, check stability too.
- A **readout** maps visible records to outputs. A deterministic readout must give the same answer on identical inputs.

### The criterion both routes use

Rows index matched events $e$, including the question, time and any randomness that affects the readings. For equal widths, common row order and a fixed evaluation scale,

$$
\exists Q\in O(m),\ FQ=G
\quad\Longleftrightarrow\quad
FF^\top=GG^\top .
$$

One direction cancels $QQ^\top$. For the other, any linear combination of the rows has the same length with the same coefficients on each side. Pairing corresponding rows therefore defines an isometry of their spans. Complete the orthonormal bases on both sides, even if the columns lack full rank. See [II §2](vol2/paper/sections/02_exact_criteria.tex).

Testing each question in isolation checks just the diagonal blocks. It misses $cs^\top$ and $sc^\top$. Compare [I §1](vol1/paper/sections/01_intro.tex), where the indices are different. There the local Grams come from unfolding a coefficient tensor. They can agree together with all cut spectra and the pairwise marginals of the normalized squared entries while real subranks are 64 and 3. These are capacities for local linear synthesis. Here we have the **entire labelled inner-product table of specific outputs**.

## JEPA researchers

Start with the [six-row example](#a-six-row-counterexample) and the [common criterion](#the-criterion-both-routes-use). Derive the optimum family, then try the [transfer problem](#a-worked-transfer-problem). You need conditional expectation, projections and the variational principle for a symmetric matrix. In a finite world, functions are columns with $\langle f,g\rangle=\sum_x p(x)f(x)g(x)$.

### 1. Give each learner two tables

Read [II §4](vol2/paper/sections/04_approx_criteria.tex), [II §6](vol2/paper/sections/06_spectral_jepa.tex) and [V §1](vol5/paper/sections/01_problem.tex). One table maps deployment events $e$ to accessible histories $x_i(e)$. The other is the local positive-pair law $\pi_i(x,x')$. A pairing ID held by the evaluator may be unavailable to the learner. Deployment weights may differ from training weights.

For a given target $h$, compute $P_i h=\mathbb E[h\mid x_i]$. Under squared error the best unrestricted local reader pays $\|h-P_i h\|^2$, since the residual is orthogonal to every readable function. Exact recovery requires $h$ to be constant inside each history cell. Check whitening, width and parameter sharing separately. Average projections give useful bounds. Their eigenvalue count alone cannot decide every multi-view error criterion.

Let $\mathcal F_i$ contain the deployment outputs of **all** population minimizers at end $i$. Require every family to be nonempty. For at least two ends of equal width the question is

$$
\begin{gathered}
\forall (F_i)_i\in\prod_i\mathcal F_i,\quad \exists (Q_i)_i,\\
\forall e,i,j,\quad F_i(e)Q_i=F_j(e)Q_j .
\end{gathered}
$$

**Supply one proof step.** Why must the union of the event Gram families be a singleton? Compare optima at distinct ends by the common criterion. For two optima at one end use the same optimum from another end as a witness. For an anchored target $H$, require the singleton to be $HH^\top$. With fixed positive tolerances, independent pairwise choices may conflict. [V §4](vol5/paper/sections/04_joint.tex) gives the simultaneous test.

<details>
<summary>Can observations distinguish nonexistence from uncertainty?</summary>

Apply [IV §2](vol4/paper/sections/02_passive_decision.tex). Observe two independent fair signs $X_1,X_2$. Require a scalar report of a specified physical variable $Z$. Three candidate worlds set $Z=X_1$, $Z=X_2$, or $Z$ to an independent fair sign. All have the same observed joint law. A solution exists in the first two worlds and fails in the third. Even infinite passive data of this kind cannot decide existence.

If a physical prior excludes the third world, existence is certain. Even allowing a different sign in each world, no single scalar output equals both $X_1$ and $\pm X_2$ on the full support. One exact calibration that reveals $Z$ when $X_1\ne X_2$ distinguishes the two remaining worlds.

</details>

### 2. Recover the entire optimum family from the loss

Start with [V §2](vol5/paper/sections/02_identity.tex). Assume a tied encoder, identity prediction, squared loss and hard whitening. On positive-mass histories put $J=(\pi+\pi^\top)/2$, $D=\mathrm{diag}(J\mathbf 1)$ and $U=D^{1/2}f$. Restrict $T=D^{-1/2}JD^{-1/2}$ to the complement of the constant mode. Expanding the square gives

$$
\ell(f)=2-\frac{2}{m}\operatorname{tr}(U^\top T U),\qquad U^\top U=I_m .
$$

In the eigenbasis the trace weights each eigenvalue by a projection weight in $[0,1]$, with total weight $m$. Fill all modes above the cutoff and keep **every** admissible choice at a tie. Let $\Pi$ pick the native history at each evaluation event. Compare

$$
K=(\Pi D^{-1/2})UU^\top(\Pi D^{-1/2})^\top .
$$

A split eigenspace matters if deployment can see its freedom. Even when both native cutoffs are gapped, compare the two labelled matrices. If training assigns zero mass to a deployed history whose encoding is free, change its length to build a counterexample.

**Reconstruct [V §5](vol5/paper/sections/05_phase.tex).** Let $Z,A$ be independent and uniform modulo 3, and $Y=Z+A$. The first learner reads $Z$. If the second reads only $Y$, the two triangles align at each fixed phase $A$, yet $Y$ and $Z$ are independent when pooled. Now give the second learner $(A,Y)$. With probability $\rho$, keep $Z$ and redraw $A$ in a positive pair. Otherwise leave both fixed.

On the nine histories the transition is $(1-\rho)I+\rho P_Z$. After centring, the two contrasts of $Z$ score 1 and the other six score $1-\rho$. At width two an aligned optimum exists at $\rho=0$. Every optimum aligns for $\rho>0$. Using the section's excess loss $\eta$, to hold the worst pooled error below or equal to $0.1$ for $\rho>0$ requires $\eta/\rho\le1-0.9^2=0.19$. This is a scale to check when changing the sampler.

### 3. Recompute near-optima when you change the head

Read [V §6](vol5/paper/sections/06_learned.tex) and [VI §§1–2](vol6/paper/sections/response.tex). Given $u=(x,a)$, draw two conditionally independent futures $Y,Y'$. The head sees only $(f(x),a)$. With $\mu_f(u)=\mathbb E[f(Y)\mid u]$, conditional variance gives

$$
\begin{aligned}
m\mathcal L&=\tfrac12\mathbb E\|f(Y)-f(Y')\|^2\\
&\quad+\mathbb E\|\mu_f(u)-g(f(x),a)\|^2 .
\end{aligned}
$$

The first term supplies an oracle lower bound. For the second term to vanish, identical head inputs must require identical conditional means. Two codes can approach each other as the predictor grows steeper. At the collision the required means may remain different.

Compute attained solutions and limits of vanishing-excess sequences separately. For a finite evaluation table, VI checks boundedness at some positive slack and asks whether the limiting Gram sets at every end reduce to the same singleton. An alternative uses one-sided derivatives of optimal values under bounded Gram perturbations, with a scale check. For optimizer reachability, continue to [VI §7](vol6/paper/sections/optimization.tex), [§10](vol6/paper/sections/masking_addendum.tex) and the [epilogue](vol6/paper/sections/closing.tex). For a Lipschitz head or a soft covariance penalty, use [V §7](vol5/paper/sections/07_stability.tex) or [§9](vol5/paper/sections/09_soft_covariance.tex).

### 4. Choose disclosure before choosing a fit

Read the [Interlude](INTERLUDE.md) and the action and training tests in [VII §2](vol7/paper/sections/flow.tex). Let $H$ be an orthonormal target frame, $V$ the centred functions of the published record, and $P_V$ the projection onto $V$. For the finite, self-adjoint, positive semidefinite pair operator $T$, hard whitening and the three head classes in that section, check

$$
H\subseteq V,\qquad P_V(TH-H(H^*TH))=0,
$$

$$
\sup_{v\in V\ominus H,\ \|v\|=1}\langle v,Tv\rangle
<\lambda_{\min}(H^*TH).
$$

First the target must be readable. Next the compressed operator must preserve its span. Sum the residual in each public cell with its probability weights. Finally, no competitor may tie the weakest selected direction. Here $H$ also denotes its span, and $*$ uses the weighted inner product. With negative eigenvalues, squaring can reorder modes. Redo the argument for each head.

For future service, take any two pasts admitting a common continuation that requires different answers. Their surviving states must be distinguishable. At one cut with a common suffix domain, fixed public cells and a free decoder, list the vector of responses to all continuations. Count distinct vectors in each cell and take the maximum to obtain the minimum peak private alphabet. Across multiple cuts, show that the retained information suffices to update the next state.

### A worked transfer problem

Try this teaching example using VII §2. The calculation concerns the stated family of releases. Here $V$ now denotes the second sign.

Two independent fair signs $U,V$ persist across a positive pair with probabilities $a=1/2,b=3/4$ respectively. Otherwise redraw each independently. Learn $U$ now and answer $V$ later. At each endpoint independently draw $M\sim\mathrm{Bernoulli}(r)$ independently of both signs, with $0<r<1$. Publish $(U,M,MV)$ and retain $V$ privately when $M=0$. Use one centred, unit-variance scalar with identity prediction and squared loss.

**Question.** How large can $r$ be while every optimum selects $U$? What changes if the endpoints share the public coin?

<details>
<summary>Show the derivation and check the nonlinear competitors</summary>

Six visible states have five centred directions. Let $W=MV/\sqrt r$ and $B=(M-r)/\sqrt{r(1-r)}$. Here is a complete orthonormal basis and its pair eigenvalues.

| Direction | $U$ | $W$ | $UW$ | $B$ | $UB$ |
| --- | --- | --- | --- | --- | --- |
| Eigenvalue | $a$ | $rb$ | $arb$ | 0 | 0 |

For example $\mathbb E[WW']=\mathbb E[MM']\mathbb E[VV']/r=r^2b/r$. Independence and sign symmetry remove the mixed terms. Completing the basis makes the claim cover all nonlinear functions of the public record.

Only $\pm U$ win for $r<2/3$. At equality every unit vector in the leading plane ties. Below the threshold put $d=a-rb$. For a candidate with correlation $t$ to $U$, the excess loss is at least $2d(1-t^2)$. Thus the sign-aligned mean squared error satisfies $2(1-|t|)\le\eta/d$ at excess at most $\eta$.

Two private states suffice and are necessary in the worst cell. The conditional entropy is $1-r$ bits. Approaching the threshold saves average storage while exhausting the stability margin. With a shared coin, $B=B'$ itself scores 1 and beats $U$. Updating only the score of $W$ would miss the winner.

</details>

**Continue.** Give the coins correlated values, preserving their marginal $r$ and independence from the sign process. Use $\mathbb E[MM']$ to compute the scores of both $W$ and $B$. Recover the independent and shared endpoints. [Check the result numerically](#experiment-2).

Researchers can proceed to [where the routes meet](#where-the-routes-meet) to reason about a question arriving after the write.

## ML engineers

Read the [six-row example](#a-six-row-counterexample) first. Suppose a team fits a new alignment matrix for each of ten tasks. Every error is small. Can it reuse one downstream reader? Try these three experiments with NumPy and the repository.

### Experiment 1

Predict the error of the six-row example with separate calibrations, pooled calibration and a calibration fitted on colour and transferred to size. Use an orthogonal Procrustes fit. Each row is a sample. The code reports mean squared error per coordinate.

```python
import numpy as np

c = np.array([[2.], [-1.], [-1.]])
s = np.array([[1.], [-2.], [1.]])
c, s = c / np.sqrt(2), s / np.sqrt(2)
A = np.vstack((c, s))
B = np.vstack((c, -s))

def fit(X, Y):
    u, _, vt = np.linalg.svd(X.T @ Y)
    return u @ vt

def mse(X, Y, Q):
    return np.mean((X @ Q - Y)**2)

for X, Y in [(c, c), (s, -s), (A, B)]:
    err = mse(X, Y, fit(X, Y))
    print(round(err, 6))
print(round(mse(s, -s, fit(c, c)), 6))
```

Expect `0, 0, 2, 4`. The pooled cross moment is zero, so either sign works equally well. Give colour evaluation weight $w$. Choosing the positive sign costs $4(1-w)$ and the negative sign costs $4w$. With 99% colour the best pooled error is 0.04 while size still costs 4. For large tables accumulate $X^\top Y$ for the fit. For weighted pairs use $X^\top D Y$ and score with the same weights.

**On real outputs**, keep the object ID, request, time, subject and both readings on the same row. Split calibration and test by independent object or subject. Fit $Q$ once on calibration rows. Report pooled test error, worst-group error and the diagnostic obtained by refitting within each group. If calibration misses some directions, the map there may be nonunique. Check the rank and held-out directions before attributing the failure. Report centring, rescaling and rewhitening as separate protocols.

### Experiment 2

Predict which scalar wins directly from the positive pairs. Use the signs in the [worked transfer problem](#a-worked-transfer-problem). The code enumerates joint masses. With probability `shared` both endpoints use the same reveal decision, otherwise they draw independently.

```python
import numpy as np

def sign_joint(a):
    base = np.ones((2, 2)) / 4
    return a*np.eye(2)/2 + (1-a)*base

def scores(r, shared):
    p = np.array([1-r, r])
    mask = (1-shared)*np.outer(p, p)
    mask += shared*np.diag(p)
    u = sign_joint(.5)
    v = sign_joint(.75)
    J = np.kron(np.kron(u, v), mask)
    ids = [0, 1, 0, 2, 3, 4, 3, 5]
    view = np.eye(6)[ids]
    joint = view.T @ J @ view
    d = np.sqrt(joint.sum(axis=1))
    base = np.outer(d, d)
    T = joint/base - base
    vals = np.linalg.eigvalsh(T)
    return vals[-2:][::-1]

cases = [(.5, 0), (2/3, 0)]
cases += [(.9, 0), (.5, 1)]
for r, shared in cases:
    top = scores(r, shared)
    print(np.round(top, 4))
```

The eight rows of `J` follow binary order $(U,V,M)$ with $M$ changing fastest. When $M=0$, `ids` merges rows differing only in $V$, such as rows 0 and 2. Subtract the constant direction using the outer product of the square roots of the masses. The leading two scores are `(0.5, 0.375)`, `(0.5, 0.5)`, `(0.675, 0.5)` and `(1, 0.75)`. The target wins alone, ties, loses to the other sign, then loses to the reveal flag. The known joint table and basis identify the directions. With unknown data map the eigenvectors back to events and test their relationship with the target or clock. The scores alone do not name the winner.

<details>
<summary>Derive and check an intermediate case</summary>

Let $\lambda$ be `shared`. Both endpoints reveal with probability $r^2+\lambda r(1-r)$, so $W$ scores $b[r+\lambda(1-r)]$ and $B$ scores $\lambda$. Multiplying either by $U$ multiplies its score by $a$. At $r=1/2$, the first tie occurs at $\lambda=1/3$. Add `(.5, 1/3)` to `cases` and expect two scores of 0.5. Only within-pair dependence changed. Each endpoint kept the same marginal reveal probability.

</details>

### Experiment 3

Run the PowerShell block from the repository root with Python 3.12 and NumPy or a compatible environment. In other shells run the `python` commands in the two indicated directories. Predict which pairs of apparently conflicting results can occur together.

```powershell
Push-Location vol5/lean/examples
python -B compare.py learned.json
Pop-Location

Push-Location vol10
python -B policy.py late 52 1
python -B policy.py late 62 1
Pop-Location
```

- The [four-state input in V](vol5/lean/examples/learned.json) gives `all_optima_align = true` and `all_vanishing_excess_sequences_align = false`. Every attained optimum aligns, yet a sequence can approach optimal loss and stay misaligned. Locate the input collision in the [head argument](vol5/paper/sections/06_learned.tex).
- The [controller in X](vol10/policy.py) with 52 states answers early half the time on average over late questions, yet the early quota for question 1 is zero in both public cells. At 62 states the average rises to $2/3$. Append `--word 3001` to the last Python command. For that particular four-symbol word the two cells have write probabilities $1/3$ and $2/3$. One waits and the other answers negatively. Distinguish averaging over questions, conditioning on a question and cell, and fixing the object. For 52 states, switch the question ID to 0. Both quotas become 1, explaining the average of one half.

### Back to your data

| Observation | Discriminating check | Limit of the inference |
| --- | --- | --- |
| Local fits pass but one fixed map fails | Compare cross-request blocks and held-out residuals on matched rows | First rule out rank and scale issues |
| Modalities agree suspiciously well | Within exchangeable repeats, keep subject, phase and relative time fixed and permute pairing | If agreement persists, the shared template might suffice. Check counts per stratum |
| Losses agree while geometry varies | Train independent fits with the same data and objective. Report dispersion and the worst observed case | A finite set of runs cannot enumerate population optima |
| More public history hurts the current task | Hold evaluation fixed. Change accessible fields and pair sampling separately, including timing, omissions and action logs | Removing a field at inference changes a different experiment from retraining |

[III §3, pp. 5–6](vol3/paper/main.pdf) gives an empirical comparison on 1,046 load-confirmed steps from five held-out subjects. Remove the subject, planned phase and relative-time templates. Fix the feature table used in the paper and set a one-dimensional tolerance of 0.30.

| Modalities | Best error | Pass |
| --- | ---: | --- |
| Kinematics and ground reaction force | 0.1180 | Yes |
| Ground reaction force and EMG | 0.2303 | Yes |
| Kinematics and EMG | 0.2814 | Yes |
| All three | 0.3120 | No |

Each pair could select its own directions. That is how every pair passes while the triple fails. Three fixed outputs with identical labelled Grams would admit one common calibration.

## Where the routes meet

**The user chooses the question only after memory has been written.** Predict what changes, then work through these four tests.

1. **Draw the timeline.** When is the object released? Does the writer know the question? Who sees the decision, the wait and the old answers? Compare [VIII §§6–7](vol8/paper/sections/early.tex) with the visible information at each probe in [X §1](vol10/paper/sections/experiment.tex).
2. **Recover relative coordinates.** Each question can be solved locally with a separate rotation. [VIII §11](vol8/paper/sections/geometry.tex) writes a shared comparison as $Q_i u_e=Q_j u_e$. In two dimensions, agreement on just the first axis permits a reflection of the second. What if we add a second independent direction? The maps agree on a basis and hence coincide.
3. **Price memory under a single protocol.** [IX §1](vol9/paper/sections/protocol.tex) allows the batch output width to grow. In [§2](vol9/paper/sections/history.tex) hold three columns, an admissible positive switching rate and positive aggregate error tolerance fixed. Future answers must remain exactly recoverable. Reveal two random coordinates and a third with probability $\theta$. The two equal-cut-spectrum worlds cost 4 and $4+\theta$ private bits per object asymptotically. Set $\theta=0$, then change tolerance to zero. The gap goes from 0 to 1. Record width, error normalization and history access whenever comparing rates.
4. **Try to make both learners wrong together.** In the four-label experiment of [X §2](vol10/paper/sections/rotation.tex), a public copy of the full object and a common switching probability can give perfect agreement while mixing in the other question. Under the specified coupling, the same accessible information, the same head class, within-request whitening and distinct $p,q\in(0,1/64]$, the bound is

$$
\frac{|p-q|}{24}\sqrt{\Xi}\le \min_{R\in O(3)}\|F_pR-F_q\|_{L^2}
\le \frac23\sqrt{\Xi}.
$$

Here $\Xi$ measures how far the conditional law of the other label departs from uniform given the current reading, probe information and archive. Exact agreement forces $\Xi=0$. Nearby rates give a weak lower bound. For heterogeneous histories or heads check [Appendix B](vol10/paper/sections/rates.tex) before transferring any bound.

**Your next exercise.** Split a record between two recipients. Which conditional distributions change if the logs are merged? List what remains indistinguishable to each recipient and which distinctions reappear at the merge. Check the $4n+1$ versus $5n$ bits in the cyclic example of [X §9](vol10/paper/sections/receivers.tex). Message length alone cannot answer the question.

### Why keep one bit of the past?

Try this exercise for [IX §3](vol9/paper/sections/channels.tex). Let past $A$ and present cue $B$ be independent fair signs and set future $C=AB$. List the four equiprobable triples. Every pair is independent, so either $A$ or $B$ alone predicts a conditional mean of zero for $C$. Yet $\mathbb E[ABC]=1$.

Fix an empty public record. The writer has no other information source and has yet to see $B$. Store $A$ in one bit and $C$ becomes exactly recoverable on seeing $B$. A single private state fails because at fixed $B$ the two pasts require opposite answers. This is the action test. Now freeze $B$. Multiplication either leaves every sign alone or flips every sign together. All distances are unchanged. **Perfect reactivation of this channel cannot reverse a similarity ranking.**

For many channels, first specify joint decoding rights, minimum gain and cross-talk. [IX §7](vol9/paper/sections/scope.tex) gives a control where the separation disappears under free joint decoding with equally weighted prediction of all future coordinates. Follow ATG for weak-gain asymptotics and [the SAC conditional extension in VII §2](vol7/paper/sections/flow.tex) for costs given an existing record.

## Taking the question to language models

This exercise identifies assumptions needed for transfer. The ten volumes do not establish uniqueness of a Transformer hidden layer.

### What can next-token probabilities identify?

Fix a vocabulary, labelled prefixes and a readout position. Begin with a bias-free interface with separately adjustable representations and head. Let $H$ collect hidden rows, $W$ be the vocabulary head and the probabilities be $\mathrm{softmax}(HW)$. For any invertible $A$, $(HA)(A^{-1}W)=HW$. A stretch can preserve the distribution and change distances.

**Derive a sufficient condition.** Assume positive probabilities. Take log odds against token 0 to remove the row-wise softmax constant. Column $j$ of $\Delta W$ is $w_j-w_0$. Distribution equality gives

$$
L_{ej}=\log\frac{p(j\mid e)}{p(0\mid e)},\qquad
L=H_1\Delta W_1=H_2\Delta W_2 .
$$

For equal width $m$ and $\operatorname{rank}L=m$, both hidden column spaces equal that of $L$. Hence $H_2=H_1A$ for invertible $A$. If $H_i^\top D H_i=I$ for the same positive diagonal weight matrix $D$, substitution gives $A^\top A=I$. The conclusion concerns this prefix set, readout interface and scale.

**Break a premise.** Set the last row of $\Delta W$ to zero. The last hidden column can change freely without changing the distribution. Even with whitening, choose two distinct directions in the weighted orthogonal complement of the other columns when its dimension is at least two. Row normalization alone does not give whitening across prefixes. For tied weights, biases or intermediate layers, check which changes the architecture can realize. For related language-model identifiability results see [Marconato et al., AISTATS 2025](https://proceedings.mlr.press/v258/marconato25a.html).

### An experiment that separates the claims

Use the same objects in colour and size prompts. Predeclare position, layer, token correspondence and scale. Hold out objects with the same split across questions. Report task performance, then separate versus single calibration, then faithfulness to the target relations. Correct answers with different cross blocks reveal a mismatch at the selected layer. Agreement with wrong answers calls for a shared-bias check. For different widths define a common readout and fitting budget before applying the equal-width criterion.

## Index by question

Open a volume title for the typeset PDF. The middle column gives section numbers and their starting pages. Section links open the LaTeX source so you can follow a formula label into the proof.

| Question | First reading | When to go deeper |
| --- | --- | --- |
| [I. What can pairwise summaries miss?](vol1/paper/main.pdf) | [§1](vol1/paper/sections/01_intro.tex) p. 1, Table 1 on p. 2 | §§2–5 for the subrank separation, [§6](vol1/paper/sections/06_atg_sac.tex) for arithmetic tensor geometry (ATG) and simultaneous adelic comparison (SAC) |
| [II. Which directions are readable?](vol2/paper/main.pdf) | [§2](vol2/paper/sections/02_exact_criteria.tex) p. 3 · [§4](vol2/paper/sections/04_approx_criteria.tex) p. 8 · [§6](vol2/paper/sections/06_spectral_jepa.tex) p. 13 | Revisit §4 to distinguish two and multiple views, average and worst direction |
| [III. Can a reader transfer?](vol3/paper/main.pdf) | [§3](vol3/paper/sections/03_gait.tex) p. 5 · [§4](vol3/paper/sections/04_reuse_theory.tex) p. 7 | Separate permitted environmental whitening from fixed readout, then see §7 for finite samples |
| [IV. Can observations settle existence?](vol4/paper/main.pdf) | [§2](vol4/paper/sections/02_passive_decision.tex) p. 3 · [§5](vol4/paper/sections/05_active_control.tex) p. 12 | Compatible worlds can all say yes and still lack a common recipe. Check the intersection |
| [V. How do pairs select geometry?](vol5/paper/main.pdf) | [§5](vol5/paper/sections/05_phase.tex) p. 10 · [§1](vol5/paper/sections/01_problem.tex) p. 2 · [§2](vol5/paper/sections/02_identity.tex) p. 4 · [§6](vol5/paper/sections/06_learned.tex) p. 12 | §§3–4, 7, 9 for joint tolerances, head changes and soft whitening |
| [VI. Can geometry drift at low loss?](vol6/paper/main.pdf) | [§2](vol6/paper/sections/response.tex) p. 4 · [§7](vol6/paper/sections/optimization.tex) p. 21 · [§10](vol6/paper/sections/masking_addendum.tex) p. 34 | Use update rules, barriers and step bounds for trajectory claims |
| [VII. What should survive privately?](vol7/paper/main.pdf) | [§2](vol7/paper/sections/flow.tex) p. 4 · [§22](vol7/paper/sections/redraw.tex) p. 56 · [§25](vol7/paper/sections/limits.tex) p. 65 | Check allowed access, reset and delayed records for the specific apparatus |
| [VIII. What if similarity changes?](vol8/paper/main.pdf) | [§1](vol8/paper/sections/setting.tex) p. 2 · [§6](vol8/paper/sections/three.tex) p. 11 · [§11](vol8/paper/sections/geometry.tex) p. 20 · [§12](vol8/paper/sections/outlook.tex) p. 24 | Use appendices for exact storage, cue prices or counts of comparisons |
| [IX. When does history change capacity?](vol9/paper/main.pdf) | [§1](vol9/paper/sections/protocol.tex) p. 2 · [§2](vol9/paper/sections/history.tex) p. 3 · [§7](vol9/paper/sections/scope.tex) p. 8 | For separated past, cue and future products study [§§3–6](vol9/paper/sections/channels.tex) and the free joint decoder control |
| [X. When should history be released?](vol10/paper/main.pdf) | [§1](vol10/paper/sections/experiment.tex) p. 2 · [§2](vol10/paper/sections/rotation.tex) p. 3 · [§3](vol10/paper/sections/control.tex) p. 4 · [§7](vol10/paper/sections/choice.tex) p. 8 · [§9](vol10/paper/sections/receivers.tex) p. 10 | §§4–6, 8 for early service, online decisions or deadlines |

**A completion test.** Change one premise. Specify the new visible inputs, target, error and order of quantifiers. Identify the first equality in the old proof that no longer follows. Give a small joint table or a counterexample, then state what assumption would repair that step. For a machine-checked claim, match the exact Lean statement and hypotheses using the [verification guide](REPRODUCE.md). Keep analytic arguments, finite enumeration and measurements distinguishable.
