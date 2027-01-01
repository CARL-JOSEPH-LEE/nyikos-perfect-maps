# 局部紧且局部可度量空间的零维完美原像

**二进制展开能把一个零维空间映满整条闭区间。换成一个局部紧、局部可度量，却未必整体可度量的空间，还能这样做吗？**

**Hexagon 英文预印本**　[Zero-Dimensional Perfect Preimages of Locally Compact, Locally Metrizable Spaces](https://hexagonmath.org/2612.11278v1)

[Zhongshu Li](https://hexagonmath.org/users/user_abbd0e08-0f77-45cf-b74a-f015d55821b1) · 2612.11278v1 · [阅读 PDF（9 页）](https://hexagonmath.org/pdf/2612.11278v1) · [下载 LaTeX 源码](https://hexagonmath.org/src/2612.11278v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.11278v1) · [引用信息](CITATION.cff)

[查看原题第 11 页](https://people.math.sc.edu/nyikos/Ku.pdf#page=11) · [Goldbach 原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L415) · [含有限权的主定理](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/aece7f40e56e88c7a7a15d3d0a42d5f5b93345ae/Paper/Main.lean#L32) · [有界情形](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/03a59973828dddda5fb5c6fc4822fbf20160798e/Paper/Statements.lean#L73)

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
- 若 $X$ 中每个可数子集的闭包都紧，$Y$ 也有这一性质。这就是 $\omega$-有界性。若已知 $X$ 局部可度量且 $\omega$-有界，则局部紧性可以推出，无须另作假设。

## 一个点可以有两个编码

二进制里的 $(0.1000\ldots)_2$ 和 $(0.0111\ldots)_2$ 都表示 $1/2$。这个例子提示了证明的方向。**允许一个点有多个编码，只要每个非零极限编码都能唯一地还原一个点。**

给定一族集合，逐一记录点 $x$ 是否属于其中的每个集合，得到由零和一组成的编码 $e(x)$。当点越过某个集合的边界时，相应的位可能突然改变。只保留原有编码，就可能漏掉从边界另一侧趋近所得的极限。

例如，在闭区间 $[0,1]$ 上记录一个点是否属于 $[1/2,1]$。从左侧趋近 $1/2$ 时，这一位始终为零，到达切点时却变为一。我们把点的位置和编码放在一起，再取图像闭包，便能保留这两种取值。对证明中选取的整个集合族 $\mathcal F$，每个非零极限编码 $v$ 都能按下式还原出唯一的点 $x$。

$$
\{x\}=\bigcap_{\substack{P\in\mathcal F\\v(P)=1}}\overline P .
$$

为什么原像仍然局部可度量？固定一个取值为一的坐标 $P$ 后，若两个集合与 $P$ 的交相同，那么在这一片区域里，它们对应的坐标值就相同。这样的交集至多有可数多种。每种选一个代表，便可用可数多个坐标区分这片区域里的所有点。

全零编码何时出现？恰好在 $X$ 非紧时。此时只要求有限多个坐标都为零，总能在相应集合之外找到一个点。因此全零编码是一个极限，却不代表 $X$ 中的点。

## 第 461 题与本文各自解决了什么

《拓扑学中的未解问题 II》第 25 章的[问题 7](https://people.math.sc.edu/nyikos/1000.pdf#page=7)在 Goldbach 中编为[第 461 题](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L909)。它给定一个无限基数，问能否把权为这个基数的局部可度量 $\omega$-有界空间换成同权、同样满足这两个条件的零维空间。[@kamyururi 的原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L606)提供了本文用到的可数迹族。

[Nyikos 的第 8 题](https://people.math.sc.edu/nyikos/Ku.pdf#page=11)指定了要映到的空间 $X$。李忠恕的[原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L415)利用图像闭包构造到这个 $X$ 的完美满射，并同时控制不可约性、基数、权及 $\omega$-有界性。本仓库进一步给出编码同胚和解码公式，并把主定理及其有界推论的权等式明确写到有限权情形。

## 形式化证明索引

表中优先链接到 Goldbach 首次收录相应证明的提交。其余链接指向本仓库首次给出对应声明的版本。

| 主题 | 证明内容 | 源码 |
| --- | --- | --- |
| 定理 1.1 | 不可约完美满射、同基数、同权及有界性 | [原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L415) · [含有限权的完整陈述](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/aece7f40e56e88c7a7a15d3d0a42d5f5b93345ae/Paper/Main.lean#L32) |
| 引理 3.1 与第 4 节 | 在每个紧集上至多有可数多种迹 | [定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L291) · [分层构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L412) · [旧集合的迹](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L472) · [极大延拓](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L606) |
| 第一投影 | 图像闭包到原空间的完美满射 | [构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L155) · [满射](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L164) · [完美性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L168) |
| 命题 3.2 | 非零极限编码与图像闭包一一对应 | [单射](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L221) · [同胚](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/f5192e79a37fc1151762f7a7de347260b321ac49/Paper/Codes.lean#L65) · [图像上的解码](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/f5192e79a37fc1151762f7a7de347260b321ac49/Paper/Codes.lean#L74) · [公式（3）](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/03a59973828dddda5fb5c6fc4822fbf20160798e/Paper/Statements.lean#L18) |
| 命题 3.3 | 每个紧集都落在一块紧且可度量的开闭片中 | [可度量坐标片](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L94) · [正坐标](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L208) · [紧集的可度量性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L242) · [开闭片](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/03a59973828dddda5fb5c6fc4822fbf20160798e/Paper/Statements.lean#L31) |
| 零向量 | 全零编码是极限当且仅当原空间非紧 | [非零编码空间](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L33) · [紧性判据](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/03a59973828dddda5fb5c6fc4822fbf20160798e/Paper/Statements.lean#L43) |
| 不可约性 | 将映射限制到极小闭子空间 | [不可约限制](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L103) |
| 基数与权 | 保持基数和权 | [小基数情形](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L46) · [大基数情形](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L65) · [同权](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L314) · [限制后同权](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L372) |
| 推论 6.1 | 在 $\omega$-有界情形下去掉局部紧性假设 | [局部紧性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L675) · [含有限权的推论](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/03a59973828dddda5fb5c6fc4822fbf20160798e/Paper/Statements.lean#L73) · [同权存在性](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/blob/f5192e79a37fc1151762f7a7de347260b321ac49/Paper/Consequences.lean#L25) |

## 如何复核

证明采用 [Lean 4.36.0](lean-toolchain) 和[固定版本的数学库](lake-manifest.json)。安装好 Lean 工具链管理器后，在仓库根目录依次运行以下命令。

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

[公理检查清单](Audit.lean)覆盖 31 项声明。核验结果只涉及命题外延、经典选择和商类型公理。两个原始文件保留了原有的导入方式，编译器可能提示采用新的模块系统。

## 来源、致谢与许可

- [李忠恕，局部紧且局部可度量空间的零维完美原像](https://hexagonmath.org/2612.11278v1)，Hexagon 预印本 `2612.11278v1`，2026 年 12 月 29 日。
- [哥德巴赫研究台的题目](https://www.goldbach.tech/problems/book-problems/?lemma=L-book-problems-nyikos-perfect-resolution) · [本文的原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c1f7369eb91ebe2e8ee2c9668b741139049aa08a/lean/Conjectures/BookProblems/NyikosPerfectResolution.lean#L1) · [第 461 题的原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/75d1b804b6b11b9fa51172a248d0631acd33d273/lean/Conjectures/BookProblems/BookProblem461.lean#L1)
- 感谢 `@kamyururi` 公开第 461 题的证明，感谢[我们的哥德巴赫社区](https://www.goldbach.tech/)提供研究与验证平台。OpenAI Codex 参与了数学研究、形式化及文稿撰写。
- Hexagon 预印本采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。代码采用 [Apache 2.0 许可证](LICENSE)。原始文件的出处、校验值及权利说明见[来源声明](NOTICE)。引用 Lean 证明时请注明所用的提交哈希。

## Palomar 核验版本

本分支将论文配套代码迁移到 Lean 模块系统。上文的历史链接、文件哈希及原样保留的说明均对应[迁移前的版本](https://github.com/CARL-JOSEPH-LEE/nyikos-perfect-maps/tree/2ccc62a5d4d6e4d49ee3eaca0100c3b29cb41ee5)。

核验范围见[独立命题](Challenge.lean)、[证明入口](Solution.lean)和[来源与范围说明](formalization.yaml)。命题文件按核验规范留空。证明入口单独导入已证明的模块，不导入命题文件。

```sh
lake exe cache get
lake build Challenge Solution
```
