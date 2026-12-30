# 不可数 Cantor 立方体上普遍 Baire 集的 Wadge 半线性失败

**原题**：Daisuke Ikegami 与 Matteo Viale, *Universally Baire sets in* `2^κ`, [arXiv:2412.16546v1](https://arxiv.org/abs/2412.16546v1)，2024 年 12 月，第 4 节 [Question 1，第一问，第 15 页](https://arxiv.org/pdf/2412.16546v1#page=15)。这也是 Yurii Khomskii、Giorgio Laguzzi、Benedikt Löwe 与 Ilya Sharankou, *Questions on generalised Baire spaces*, Mathematical Logic Quarterly 62 (4–5), 439–456 (2016)，[DOI 10.1002/malq.201600051](https://doi.org/10.1002/malq.201600051)，[Question 3.53 第一问](https://www.math.uni-hamburg.de/en/personen/khomskii/papers/epdf.pdf#page=15) 的同一个问题。

**结论**：对于每一个不可数基数，答案均为否；甚至两个闭集就足以构造 ZFC 反例。原问中的任何大基数假设都不能排除此反例。这解决的是两篇文献同一问题的第一问，不声称解决第二问关于 Wadge 度严格序的良基性。

## 1. 原题的拓扑与定义

令 $\kappa$ 为不可数基数，$X=2^\kappa$。按 2024 原文第 2 节第 2 页，$X$ 采用**乘积拓扑**，其基本开柱为

\[
 [s]=\{x\in X:s\subseteq x\},\qquad s:F\longrightarrow 2,\quad F\subseteq\kappa\text{ 有限}.
\]

这并非允许任意长度 $<\kappa$ 初段柱为基本开集的 bounded topology。2016 原文 Definition 2.19 和第 3.3.2 节开头亦明确规定采用乘积拓扑。

2024 原文 Definitions 6、10、18 规定：给定完全布尔代数 $\mathbb B$，$\operatorname{St}(\mathbb B)$ 为它的 Stone 空间；$C\subseteq X$ 是 $\mathbb B$-Baire，若对于任意连续映射 $f:\operatorname{St}(\mathbb B)\to X$，$f^{-1}[C]$ 与某个开集具有 $\kappa$-meager 的对称差，即对称差可写成 $\kappa$ 个无处稠密集的并。对于一个完全布尔代数类 $\Gamma$，$\mathrm{uB}^{\Gamma}_{\kappa}$ 是所有对 $\Gamma$ 中每个代数均满足此条件的集合类。

Wadge 归约按原题定义为

\[
 C\le_W D\quad\Longleftrightarrow\quad
 (\exists f:X\to X\text{ 连续})\ C=f^{-1}[D].
\]

原题取 $\Gamma$ 为每个非零局部化都满足 $\mathrm{FA}_\kappa$ 的完全布尔代数类，在此给定大基数假设下询问任意两个 $\mathrm{uB}^{\Gamma}_{\kappa}$ 集是否必满足

\[
 A\le_W A'\quad\lor\quad X\setminus A'\le_W A.
\]

下面对任意 $\Gamma$ 给出反例，故特别覆盖原指定的 $\Gamma$。

## 2. 全部闭集均满足原题的普遍 Baire 条件

若 $C\subseteq X$ 闭，则任给完全布尔代数 $\mathbb B$ 和连续映射 $f:\operatorname{St}(\mathbb B)\to X$，集合 $K=f^{-1}[C]$ 闭。令 $U=\operatorname{int}(K)$。则

\[
 K\mathbin\triangle U=K\setminus\operatorname{int}(K)
\]

是闭且内部为空的集合；若其包含任何非空开集，则该开集也包含在 $K$ 的内部，矛盾。因此对称差无处稠密，尤其为 $\kappa$-meager（可以用空集补足所需的 $\kappa$ 项）。

于是 $C$ 是 $\mathbb B$-Baire。此论证完全不依赖于 $\mathbb B$ 的任何 forcing axiom，因此每个闭集都属于任何 $\Gamma$ 对应的 $\mathrm{uB}^{\Gamma}_{\kappa}$。

## 3. 精确反例

设 $\mathbf 0$ 是恒零函数，取

\[
 A=\{\mathbf 0\},\qquad
 A'=\{x\in X:x\restriction\omega=\mathbf 0\restriction\omega\}
   =\bigcap_{n<\omega}\{x\in X:x(n)=0\}.
\]

这里 $\omega\subseteq\kappa$，两个集合都闭，因此按 §2 都属于原题所需的普遍 Baire 类。

**第一项不成立。** $A'$ 是普通的 $G_\delta$ 集（可数个开集的交）。但是单点 $A$ 不是普通的 $G_\delta$ 集。事实上，如果

\[
 \{\mathbf 0\}=\bigcap_{n<\omega}U_n
\]

且所有 $U_n$ 开，那么可选有限集 $F_n\subseteq\kappa$，使含 $\mathbf 0$ 的基本开柱 $[\mathbf 0\restriction F_n]\subseteq U_n$。由于 $F=\bigcup_{n<\omega}F_n$ 可数而 $\kappa$ 不可数，可取 $\xi\in\kappa\setminus F$。令 $z(\xi)=1$，而 $z(\eta)=0$ 对所有 $\eta\ne\xi$。于是 $z\ne\mathbf 0$，却对所有 $n<\omega$ 满足 $z\in[\mathbf 0\restriction F_n]\subseteq U_n$，矛盾。

任何连续映射下的普通 $G_\delta$ 集的逆像仍是普通的 $G_\delta$ 集，因此不存在连续 $f:X\to X$ 使 $A=f^{-1}[A']$。故 $A\not\le_W A'$。

**第二项亦不成立。** $X\setminus A'$ 不闭：恒零点 $\mathbf 0$ 属于 $A'$，但任何包含它的基本开柱仅固定有限多个坐标，故可在一个未固定的自然数坐标上赋值 $1$、其余仍赋值 $0$，得到处于该开柱并属于 $X\setminus A'$ 的点。于是

\[
 \mathbf 0\in\overline{X\setminus A'}\setminus(X\setminus A').
\]

任何连续映射下的闭集 $A$ 的逆像都是闭集，不可能恰好是 $X\setminus A'$。故 $X\setminus A'\not\le_W A$。

综上，ZFC 已证明

\[
 \boxed{\forall\kappa>\aleph_0\quad
 \exists A,A'\in\mathrm{uB}^{\Gamma}_{\kappa}\quad
 (A\not\le_W A')\land(2^\kappa\setminus A'\not\le_W A).}
\]

证毕。

## 4. 适用范围与优先权说明

- 这与 $\kappa=\omega$ 的经典 Wadge 引理和大基数下普遍 Baire 决定性完全相容：当 $\kappa=\omega$，上述 $A=A'$，第一项恒成立。
- 关键是原文实际指定的普通乘积拓扑。在更细的 bounded topology 中，此处 $A'$ 对不可数 $\kappa$ 甚至可以成为基本开集，而本稿的第二步不再成立。
- 这里只否定半线性断言。没有从这一反例推断 Wadge 度严格序存在无限下降链，因此不声称回答原问题独立的良基性部分。
- 使用的都是初等拓扑事实，不声称这些组成事实是新定理。此处增量是将两个具体闭集代入文献的普遍 Baire 类、精确否定原文询问的析取。
- 截至 2026-12-27，核对了 2016 期刊原题与 2024 arXiv v1 最新版本；作者当前论文列表和另一个公开作者稿仍指向带 Question 1 的版本。以作者、编号、arXiv 编号、ordinary product topology、Wadge semilinearity 与 counterexample 为关键词的公开检索未看到这一确切反例的既有报道；公开 Hexagon/aiXiv 查询以及 WRS 两份索引也未见同题答案。Hexagon 站内独立复核 Ikegami、Viale、universally Baire、2412.16546、Khomskii 均无匹配，Wadge 有 1 篇无关复分析作品。逻辑上直接的反例可能早为领域专家所知，不能把未检索到先例当作新颖性证明。
