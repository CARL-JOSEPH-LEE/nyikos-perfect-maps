# 局部紧且局部可度量空间的零维完美原像

**二进制展开能把一个零维空间映满整条闭区间。换成一个局部紧、局部可度量，却未必整体可度量的空间，还能这样做吗？**

[阅读六页中文论文](docs/nyikos-zh.pdf) · [查看排版源码](docs/nyikos-zh.tex) · [查看原题第 11 页](https://people.math.sc.edu/nyikos/Ku.pdf#page=11) · [核对主定理](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/aece7f40e56e88c7a7a15d3d0a42d5f5b93345ae/Paper/Main.lean#L32)

[李忠恕](https://orcid.org/0009-0000-8241-0182) · [我们的哥德巴赫社区](https://www.goldbach.tech/)

## Nyikos 问题 8

Peter Nyikos 在一篇研究广义库雷帕族与拓扑的手稿中问，给定一个局部紧且局部可度量的空间，能否找到一个同样局部紧、局部可度量的**零维空间**，通过完美映射把它映满？如果给定的空间还满足 $\omega$-有界性，又会怎样？

**两个问题的答案都是肯定的。** 沿用原文的豪斯多夫假设。对给定的空间 $X$，可以找到零维、局部紧且局部可度量的空间 $Y$ 和完美满射 $f$，同时满足

$$
f:Y\longrightarrow X,\qquad |Y|=|X|,\qquad w(Y)=w(X).
$$

- **完美**意味着映射连续、闭，而且每个点的原像都是紧集。
- **映射还可取为不可约的**。把映射限制到 $Y$ 的任何真闭子集，就不再能映满 $X$。
- **同基数、同权**意味着两个空间的点数相同，拓扑基所需的最少元素数也相同。
- 若 $X$ 中每个可数子集的闭包都紧，$Y$ 也有这一性质。这就是 $\omega$-有界性。

## 一个点可以有两个编码

二进制里的 $(0.1000\ldots)_2$ 和 $(0.0111\ldots)_2$ 都表示 $1/2$。这个例子提示了证明的方向。**允许一个点有多个编码，只要每个编码都能唯一地还原一个点。**

给定一族集合，逐一记录点 $x$ 是否属于其中的每个集合，得到由零和一组成的编码 $e(x)$。当点越过某个集合的边界时，相应的位可能突然改变。只保留原有编码，就可能漏掉从边界另一侧趋近所得的极限。

论文第 2 页的图 1 画出了这个现象。我们把位置和编码放在一起，再取图像闭包。每个非零极限编码 $v$ 所代表的点，恰是下式中唯一的元素。

$$
\bigcap_{P\in\mathcal F,\ v(P)=1}\overline P .
$$

为什么原像仍然局部可度量？固定一个取值为一的坐标 $P$ 后，若两个集合与 $P$ 的交相同，它们的坐标值就必然相同。我们所用的集合族在 $P$ 上至多留下可数多种不同的交集。每种选一个代表，便可用可数多个坐标区分这一片区域里的所有点。

## 第 461 题与本文各自解决了什么

[第 461 题](https://people.math.sc.edu/nyikos/1000.pdf#page=7)出自 Nyikos 的另一篇文章，对应其中定理 3.2 后的第 7 题。它关心的是对于给定的无限基数，能否把权为这一基数的局部可度量 $\omega$-有界空间换成一个同权、同样满足这两个条件的零维空间。[@kamyururi 的原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L606)提供了本文用到的可数迹族。

[本文的原题](https://people.math.sc.edu/nyikos/Ku.pdf#page=11)指定了要映到的空间 $X$。李忠恕的[原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L415)利用图像闭包构造到这个 $X$ 的完美满射，并同时控制不可约性、基数、权及 $\omega$-有界性。独立仓库补充了从编码恢复原空间的公式、同胚、完整的权等式和相关推论。

## 论文与形式化证明对照

| 正文 | 证明内容 | 源码 |
| --- | --- | --- |
| 定理 1.1 | 不可约完美满射、同基数、同权及有界性 | [原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L415) · [涵盖有限权的完整陈述](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/aece7f40e56e88c7a7a15d3d0a42d5f5b93345ae/Paper/Main.lean#L32) |
| 引理 2.1 | 在每个紧集上至多有可数多种迹 | [定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L291) · [存在性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L606) |
| 式（1） | 图像闭包及其第一投影 | [构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L155) · [完美性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L168) |
| 命题 3.1 | 第二投影是同胚，每个非零极限编码确定唯一的点 | [单射](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L221) · [同胚](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/aece7f40e56e88c7a7a15d3d0a42d5f5b93345ae/Paper/Codes.lean#L65) · [解码公式](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/aece7f40e56e88c7a7a15d3d0a42d5f5b93345ae/Paper/Codes.lean#L74) |
| 命题 3.2 | 局部只需可数多个坐标 | [坐标片](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L94) · [局部可度量性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L259) |
| 引理 5.1 | 将映射限制到极小闭子空间 | [不可约限制](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L103) |
| 第 5 节 | 保持基数和权 | [小基数情形](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L46) · [大基数情形](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L65) · [同权](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L314) · [限制后同权](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L372) |
| 推论 6.1 | 在 $\omega$-有界情形下去掉局部紧性假设 | [局部紧性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L675) · [有界情形](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/aece7f40e56e88c7a7a15d3d0a42d5f5b93345ae/Paper/Consequences.lean#L8) · [同权的存在性](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/aece7f40e56e88c7a7a15d3d0a42d5f5b93345ae/Paper/Consequences.lean#L25) |

## 如何复核

证明采用 [Lean 4.36.0](lean-toolchain) 和[固定版本的数学库](lake-manifest.json)。安装好 Lean 工具链管理器后，在仓库根目录依次运行以下命令。

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

[公理检查清单](Audit.lean)覆盖 27 项声明。核验结果只涉及命题外延、经典选择和商类型公理。两个原始文件保留了原有的导入方式，编译器可能提示采用新的模块系统。

如需重新排版，可在仓库根目录运行以下命令。

~~~sh
tectonic docs/nyikos-zh.tex
~~~

论文优先使用华文宋体、华文中宋和华文楷体。缺少华文宋体时使用开源的 Fandol 字体。不同环境下的分页可能略有差异。

## 来源、致谢与许可

- [哥德巴赫研究台的题目](https://www.goldbach.tech/problems/book-problems/?lemma=L-book-problems-nyikos-perfect-resolution) · [第 461 题的原始证明](Conjectures/BookProblems/BookProblem461.lean) · [本文的原始证明](Conjectures/BookProblems/NyikosPerfectResolution.lean)
- 感谢 `@kamyururi` 公开第 461 题的证明，感谢[我们的哥德巴赫社区](https://www.goldbach.tech/)提供研究与验证平台。OpenAI Codex 参与了数学研究、形式化及文稿撰写。
- 代码采用 [Apache 2.0 许可证](LICENSE)。原始文件的出处、校验值及论文的权利说明见[来源声明](NOTICE)。引用信息见[引用文件](CITATION.cff)。
