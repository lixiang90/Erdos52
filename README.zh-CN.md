# Erdos52 · 整数和积问题

[英文论文 PDF](paper/erdos52.pdf) · [LaTeX 源码](paper/erdos52.tex) · [Lean 主文件](Erdos52.lean) · [精确证书](certificates/) · [English](README.md)

## 本稿的结论和前提

本项目研究 [Erdős 第 52 题](https://www.erdosproblems.com/52)。论文提出，在几何假设 G 下，对每个 $\varepsilon>0$，存在只依赖于 $\varepsilon$ 的 $c_\varepsilon>0$，使每个非空有限整数集 $A$ 满足

$$
\max\lbrace |A+A|,\ |AA|\rbrace \ \ge\ c_\varepsilon |A|^{54/29-\varepsilon}.
$$

指数 $54/29=1.8620689655\ldots$，距猜想的 $2$ 仍差 $4/29$。

**这是一份待独立复核的条件性研究稿。** 假设 G 断言，在共同素因子的总对数权重受最小高度控制时，坐标均非零、坐标和为零且处于线性一般位置的有理射影点数有一致上界。准确陈述见第 1 节。附录 A 给出由 [OpenAI 预印本定理 A](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L252-L296) 的有理点情形推出 G 的论证。文中将该预印本的截断 Vojta 不等式作为外部假设。本项目借助 OpenAI Codex 编写，与所引预印本的作者相互独立。

## 当前形式化结论

[主定理](Erdos52.lean)的类型为

```lean
Erdos52.sum_product_of_theorem_A
  (a : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
  (resolution : Erdos52.Geometry.ResolutionInput)
  (paths : Erdos52.Reduction.PathInput) : Erdos52.Bound
```

**除定理 A 外，仍有两项待证明的前提。** [ResolutionInput](Erdos52/Geometry/Resolution.lean) 要求在元组代数簇的主开集上构造几何模型，包括大线丛、高度比较和边界约化。[PathInput](Erdos52/Reduction/Paths.lean) 要求从熵实验推导路径和小格估计，包括具有任意小误差的单项约束。两者都是显式参数。仅以定理 A 为前提的形式化尚未完成。详细依赖见[证明地图](FORMALIZATION.md)。

## 证明分成哪几步

1. 假设存在任意大的正整数集，大小为 $n$，和集、积集都不超过 $n^{2-x}$。用 $x\log n$ 归一化，写 $N=1/x$。
2. 第 2 至 4 节从 G 推导非退化加法关系的熵恢复估计。对和、积作长噪声观测，再通过重抽倍率和加数的路径约束两个端点。
3. 第 5 至 7 节在同一中心抽取多条边，比较不同数量的旧记录所留下的信息。四行 A、B、X、Y 对应倍率与加数各取单项或二项和的四种组合。
4. 第 8 节把中心换到另一端。不同分支可以独立选择观测层数，最后两份观测的权重同为 2。第 9 节将所有约束写成四组有限系统。
5. 四组系统只要有一组可行，就必须有 $N>29/4$。于是 $x>4/29$ 不可能，得到 $2-4/29=54/29$。最后选取同号子集并处理小集合。

## Lean 实际核验了什么

| 文件 | 已形式化的内容 |
|---|---|
| [Tower.lean](Erdos52/Geometry/Tower.lean) | 用迭代超滤子构造素理想、证明保序投影相容和任意多的后续点可实现 |
| [Dimension.lean](Erdos52/Geometry/Dimension.lean) 及 [FieldBasis.lean](Erdos52/Geometry/FieldBasis.lean) | 超越次数以固定正整数为增量线性增长，选定的坐标在分式域上给出相对超越基 |
| [Independence.lean](Erdos52/Geometry/Independence.lean) 及 [LogFrame.lean](Erdos52/Geometry/LogFrame.lean) | 排除相对代数闭包上的附加线性关系，构造对数微分的对偶导子并证明 Wronskian 非零 |
| [Resolution.lean](Erdos52/Geometry/Resolution.lean) | 由定理 A 和几何构造推出 G，包含次数一判别式和截断计数的推导 |
| [Wronskian.lean](Erdos52/Geometry/Wronskian.lean) 及 [Poles.lean](Erdos52/Geometry/Poles.lean) | 广义 Wronskian、导数阶数、局部赋值条件下的行列式极点界。尚须证明解消模型满足这些局部条件 |
| [Recovery.lean](Erdos52/Entropy/Recovery.lean) 及 [Working.lean](Erdos52/Entropy/Working.lean) | 从 G 完整推出有限熵恢复、统一误差和带标签的恢复估计，含退化事件代价 |
| [Source.lean](Erdos52/Entropy/Source.lean) | 由正整数反例产生独立抽样的熵估计，含有界密度的重加权 |
| [Events.lean](Erdos52/Entropy/Events.lean) 及 [Guessing.lean](Erdos52/Entropy/Guessing.lean) | 重算条件分布时的误差、条件码长的尾界与猜中概率上界 |
| [Observations.lean](Erdos52/Entropy/Observations.lean) | 给定满足边缘熵等式及条件分解的有限实验和第一重极限，推出长观测的吸收项趋于零。仍须构造具体实验和耦合 |
| [Reduction](Erdos52/Reduction/) | 标量分支、边界五步递推、双项递推，以及从有界近似单项约束取极限 |
| [Information.lean](Erdos52/Information.lean) | 有限分布上共用噪声的逐样本恒等式，包括显式的相关项 |
| [Mixed.lean](Erdos52/Mixed.lean) | 原始前缀正部的求和与混合层比较中末两项的权重 |
| [Linear.lean](Erdos52/Linear.lean) | 稀疏整数线性组合、最大值分支和矛盾证书的正确性 |
| [Parameter.lean](Erdos52/Parameter.lean) 及四个 `Family.lean` 文件 | 把实际参数 $N\le29/4$ 的每条所需约束转到证书的固定参数 |
| [High](Erdos52/High.lean)、[CutQ](Erdos52/CutQ.lean)、[CutS](Erdos52/CutS.lean)、[Interior](Erdos52/Interior.lean) | 四组具体系统分别无解 |
| [Integer.lean](Erdos52/Integer.lean) | 从排除任意大的正整数反例到全体非空整数集的一致下界 |
| [Erdos52.lean](Erdos52.lean) | 参数门槛 `threshold` 和带假设的定理 `sum_product` |

保留原有的 `sum_product : EntropyReduction → Bound`。新定理 `entropyReduction` 已将这一中间命题归结为 G 与 `PathInput`。公理审计和数学前提需要分开看。审计通过只保证证明没有额外引入公理，不能消去定理签名中列出的假设。

## 本地复核

在仓库根目录执行以下命令。前四条只需 Python 3.10 或更高版本的标准库。

```sh
python -B -S certificates/check_mixed_layers.py
python -B -S certificates/test_checker.py
python -B -S scripts/export_lean.py --check
python -B -S scripts/export_profiles.py --check
```

四组证书共含 3,766 个分支节点、5,708 个矛盾叶子、104,082 个正整数权重。额外测试检查了 3,960 个前缀与正部计数实例，并验证检查器拒绝 12 种损坏样例。`--check` 会核对所有生成文件和可读的约束列表。

安装 [elan](https://github.com/leanprover/elan) 后可运行以下命令。项目锁定 Lean 和 mathlib 的 v4.36.0。首次执行需要下载依赖，最大一组证明可能需要几分钟。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) 打印目标、尚未形式化的前提和主要定理的公理依赖。核查时应只见到 `propext`、`Classical.choice`、`Quot.sound` 这三个标准公理。论文的编译方法见[英文说明](README.md#compile-the-manuscript)。
