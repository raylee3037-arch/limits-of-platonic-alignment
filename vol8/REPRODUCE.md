# Volume VIII 复现指南

先看[论文](paper/main.pdf)和 [results](results/) 的数值，再按疑问选择复算项目。以下命令均从 `vol8/` 目录运行，示例采用 PowerShell。形式证明的入口和边界见 [Lean.md](Lean.md)。

## 先看四个读数

下列命令只读取随包结果，不需要训练模型、下载数据或安装 Python 包。

```powershell
$early = Get-Content -Raw -Encoding utf8 results/prewrite.json | ConvertFrom-Json
$early.angles_deg
$early.threshold
$prices = Get-Content -Raw -Encoding utf8 results/visibility.json | ConvertFrom-Json
$prices.'split-hint-bank-rand' | Select-Object peak,post_peak
$prices.'cyclic-hint-bank-rand' | Select-Object peak,post_peak
$iso = Get-Content -Raw -Encoding utf8 results/isospectral.json | ConvertFrom-Json
$iso.locked.nvalid
$iso.mixed.nvalid
```

| 要核查的问题 | 应看到的结果 | 条件 |
|---|---|---|
| 问题揭晓前只留两个私有状态，最小偏角是多少 | 约 15.482°、16.685°、20.447° | 保持和切换各半，切换时保留个体。依次是副本容差达到跳变点、从较小一侧趋近跳变点、要求完全对齐 |
| 跳变点用什么量衡量 | 约 0.095004716 | 两台装置独立记录，用一个固定符号配准，比较两题中较大的均方差 |
| 四端各切口谱相同，永久公开表的私有代价能否不同 | 分别为 16 → 4 和 32 → 8 | 分裂群与循环群，有正强度提示、允许随机写入。箭头表示释放当前答案前后，单位是状态数 |
| 训练谱也相同时，全局配准是否必然相同 | 可闭合的符号模式分别有 2 和 8 种 | 五端环。前者仅有两个全同号模式，后者还允许 6 种混合模式 |

## 在副本中复算

**先另解压一份再运行写入命令。** 脚本使用自身路径定位根目录，会覆盖同名结果，单纯从别处调用原脚本仍会改写原目录。保留包内的 `results/`，多数脚本假定该目录已存在。分发包省去 `data/`、`tmp/`、`work/` 和 `paper/build/`。

本次数值运行使用 Windows、Python 3.13.5、NumPy 2.4.3、SciPy 1.17.1。行为数据脚本还导入 requests 2.34.2。建议用独立环境。下列安装命令需要软件包来源。不要启用 `-O`、`-OO` 或 `PYTHONOPTIMIZE`，许多校验依赖断言。

```powershell
python -m venv .venv
$py = (Resolve-Path .venv/Scripts/python.exe).Path
& $py -m pip install numpy==2.4.3 scipy==1.17.1
```

已有数值环境可以跳过安装，直接设 `$py = (Get-Command python).Source`。在同一个 PowerShell 会话中执行以下设置。

```powershell
$env:PYTHONUTF8 = '1'
$env:OPENBLAS_NUM_THREADS = '1'
$env:MKL_NUM_THREADS = '1'
$env:OMP_NUM_THREADS = '1'
$env:NUMEXPR_NUM_THREADS = '1'
function Invoke-Vol8Script([string]$ScriptPath) {
    Write-Host $ScriptPath
    & $py -B $ScriptPath
    if ($LASTEXITCODE -ne 0) { throw "复算未完成 $ScriptPath" }
}
```

### 优先复核三项

```powershell
Invoke-Vol8Script checks/width.py
Invoke-Vol8Script checks/visibility.py
Invoke-Vol8Script checks/prewrite.py
```

- `width.json` 中五档宽度的静态跨装置误差依次为 0、1、4/3、1、6/5。首项可能有约 $10^{-15}$ 的舍入误差。宽度一的最优解把两个候选物体判成等距。
- `visibility.json` 覆盖两种世界、两种提示、两种写入时机和两种随机性选择，共 16 种配置。核对峰值时读 `peak` 和 `post_peak`，不要把它们与条件熵混用。
- `prewrite.json` 中 `counts.sharp` 为 728，`raw_asymmetric` 为 1,260，`pairs` 为 174,780。最后一个数是对满足程序筛选条件的记录做的有序配对比较数，并非独立样本量。

### 复算所有不依赖外部数据的项目

下面包含上述三项。刚跑过时可以将它们从列表中省去。所有入口串行运行，只用 CPU。按开发机各脚本最后一次成功运行计时相加约 103 秒，不含软件安装、数据获取、论文构建和 Lean。具体时间随机器和库版本变化。

```powershell
$offline = @(
    'checks/width.py', 'experiments/request_cost.py', 'checks/across.py',
    'experiments/switch.py', 'checks/cross.py', 'checks/cone.py',
    'checks/prewrite.py', 'checks/coin.py',
    'checks/latin.py', 'checks/visibility.py', 'experiments/traffic.py',
    'checks/blocks.py', 'checks/onebit.py', 'experiments/bit_cost.py',
    'checks/closed.py', 'checks/design.py',
    'checks/world5.py', 'checks/isopair.py', 'experiments/rings.py',
    'checks/quartic.py', 'checks/frames.py'
)
foreach ($scriptPath in $offline) { Invoke-Vol8Script $scriptPath }
```

脚本通常写入 `results/同名.json`。例外和关键核查点列在下表。`experiments/population.py` 是共用的概率矩阵工具。

| 入口 | 输出和检查内容 |
|---|---|
| `request_cost.py`、`across.py` | `request.json` 给出指令预算和取向切换。后者核对不同正样本配对律、相对取向和公开分组的容量限制 |
| `switch.py` | `symmetric.json`、`jump.json`、`asymmetric.json`、`fit3.json` 分别记录对称通道、端点跳变、非对称通道、864 次局部优化 |
| `cross.py`、`cone.py` | 前者由原始概率核查坐标和导数。后者用 Python 整数区间逐块排除，两个符号分支共 40,844 个节点、20,430 个叶子。未解区域或达到节点上限均报错 |
| `coin.py` | 1,000 组写入分布和 909 组二态随机源配置，检查写入随机性与私有信息成本 |
| `latin.py`、`traffic.py` | 前者用有理数枚举后验支撑。后者重建 80 种写入与提示组合下的正样本，含移除比较优势的对照 |
| `blocks.py`、`onebit.py` | 对有限乘积构造及少一位时的代数关系做整数和有理数检查 |
| `bit_cost.py`、`closed.py`、`design.py` | 分别检验对称化、确定性写入和固定切换率。有限规模计算与渐近证明分别报告 |
| `world5.py`、`isopair.py` | 前者遍历 15 个切口共 364,500,000 个位置。后者写入 `isospectral.json`，核对系数与 150 状态算子的谱 |
| `rings.py` | `rings.json`、`angles-locked.json`、`angles-mixed.json`。两个世界各 768 个起点，在指定符号模式内优化 |
| `quartic.py`、`frames.py` | 四维例子的四次项系数趋近 1/64。三种方向设计的固定参考后一阶秩分别为 17、17、18，满秩只直接保证一阶条件 |

精确计数可逐项对照。浮点量按脚本中的残差与容差检查，重根处的基、向量符号和局部搜索轨迹可能不同。三物体三种目标的 BFGS 命中数为 245、176、254，各有 288 个起点。五端两组分别命中 635 和 639 次。保留未命中项及精度告警。命中率描述这些优化设置，全部总体最优解的结论要结合论文中的证明。protocol 记录检验设计和修订经过。

## 仅在复算人类判断时获取档案

原始标注没有随包分发。读取现有汇总无需联网。运行分析脚本时，即使已备齐本地文件，也要安装 requests。两个下载器检查已有文件并跳过匹配项。若上游版本或格式改变，脚本可能报错，应核对来源和版本后再比较。这里不需要图片、视频、训练集或预训练权重。

```powershell
& $py -m pip install requests==2.34.2
Invoke-Vol8Script experiments/get_norms.py
Invoke-Vol8Script experiments/human.py
Invoke-Vol8Script checks/ordinal.py
Invoke-Vol8Script experiments/get_triplets.py
Invoke-Vol8Script experiments/triplets.py
Invoke-Vol8Script checks/tables.py
```

- 动作和图片评分来自 [OSF 动作项目](https://osf.io/d5j3h/) 和 [OSF 图片项目](https://osf.io/smk25/)。`get_norms.py` 获取 `data/BehaviorBasedModels.mat` 与 `data/Overall_Ratings.xlsx`。`human.py` 生成 `norms.json` 和 `votes.csv`，随后 `ordinal.py` 读取两者和原始档案，写入 `ordinal.json` 与 `orders.json`。视觉与目的平均距离表的 102,660 项中有 36,650 项严格反转，单表最坏侧至少错 18,325 项。**留出参与者检验三组的总体多数反转数下界均为零**。另列的单项发现属于探索分析。
- 三图任务使用 [TPIPS 三选一](https://huggingface.co/datasets/sywang/tpips-odd-one-out) 的 `test_split.jsonl` 与 [TPIPS 二选一](https://huggingface.co/datasets/sywang/tpips-2afc) 的 `annotations.jsonl`。请先核对数据集使用条件，并在各自的 `data/tpips-*` 目录保留相应 `LICENSE`。`triplets.json` 记录三选一严格多数的 17,538 题中单表至少错 6,082 题。`tables.json` 对照只能看指令文字的选择器，含 overall 时最少 11 张表。能同时看三图时只需 3 张。
- 档案齐备以后，四个行为分析脚本的本机计时合计约 17 秒。后续分析均可直接使用本地档案。

## 重新排版

用包内现成矢量图时，只需 Python 标准库和可在命令行调用的 `pdflatex`。TeX 宏包见 [preamble.tex](paper/preamble.tex)，包括 newtx、inconsolata、microtype 和 needspace。重绘图时另需 ReportLab，本次使用 4.4.10 与随库的 Vera 字体。生成逐页预览时另需 Poppler 的 `pdftoppm`。下列三个入口按需选一个即可。若当前数值环境还未安装绘图依赖，使用后两个入口前先运行 `& $py -m pip install reportlab==4.4.10`。

```powershell
Invoke-Vol8Script paper/build.py
& $py -B paper/build.py --figures
& $py -B paper/build.py --figures --render
```

构建器写入 `paper/build/` 并覆盖 `paper/main.pdf`。重绘会读取 `results/` 中的汇总并更新 `paper/figures/`，其中人类判断用的图可直接读取随包的 `triplets.json`。预览输出到 `tmp/pdfs/`。编译只做排版，正文中的数字不会随本地复算自动修改。
