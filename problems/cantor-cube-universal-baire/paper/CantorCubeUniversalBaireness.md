# 任意基数 Cantor 立方体的普遍 Baire 测试恰好坍缩到可数立方体

**来源**：Márton Elekes 与 Máté Pálfy, *On various notions of universally Baire sets and reflection of non-Baire property in Cantor sets*, [arXiv:2610.36265v2](https://arxiv.org/abs/2610.36265v2)（2026-11-05），[Question 14.9，第 49 页](https://arxiv.org/pdf/2610.36265v2#page=49)。原问紧普遍 Baire 性是否等价于从一切基数 Cantor 立方体 $2^\kappa$ 出发的普遍 Baire 性。

**结论**：

1. ZFC 中，所有 Cantor 立方体的测试与单个 $2^\omega$ 的测试完全等价，从而与紧可度量空间普遍 Baire 性完全等价。
2. CH 下，紧普遍 Baire 性严格强于这一测试。反例可取原文 Example 4.9 的 Sierpiński 集。因此 Question 14.9 所述的普遍等价不是 ZFC 的定理（相对于 ZFC 的一致性）。

这里不声称 ZFC 能无附加假设地构造反例，也不把原文 Question 14.3 的更强要求“在 ZFC 中是否存在反例”说成已经解决。本稿的新论证是所有基数立方体的测试坍缩；用于否定普遍等价的 Sierpiński 集由原作者给出。

## 1. 定义

按原文 Definition 1.1，若 $\mathcal F$ 是一类拓扑空间、$X$ 是 Polish 空间、$A\subseteq X$，则 $A$ 为 $\mathcal F$-universally Baire 指：
\[
 \forall Y\in\mathcal F\ \forall f:Y\longrightarrow X
 \ (f\text{ 连续}\Longrightarrow f^{-1}[A]\text{ 在 }Y\text{ 中具有 BP}).
\]
“BP” 指与某开集有第一纲对称差。这里的 $2^\kappa=\{0,1\}^\kappa$ 具有通常的乘积拓扑；并非广义 Baire 空间中使用的允许任意长度 $<\kappa$ 柱条件的更细拓扑。紧普遍 Baire 性的测试域是所有紧拓扑空间，特别包含每个 $2^\kappa$。

## 2. 任意连续映射只依赖可数多个坐标

**引理**（ZFC）。设 $I$ 是任意指标集、$X$ 是可度量空间、$f:2^I\to X$ 连续。那么存在可数 $J\subseteq I$ 和连续映射 $h:2^J\to X$，使
\[
 f=h\circ\pi_J,
\]
其中 $\pi_J:2^I\to2^J$ 是坐标投影。$J$ 允许有限或空。

**证明。** 固定 $X$ 的一个相容度量 $d$。对每个 $n\ge1$ 以及每个 $x\in2^I$，由 $f$ 连续，在 $x$ 的原像邻域内可取一个基本开柱 $U$，使 $f[U]$ 的直径小于 $2^{-n}$。这样的柱覆盖整个 $2^I$。由紧性选有限子覆盖 $\mathcal U_n$。

每个 $U\in\mathcal U_n$ 由有限多个坐标及其取值定义。记 $J_n$ 是所有这些有限坐标集合之并，仍是有限集。令 $J=\bigcup_{n\ge1}J_n$，这是可数集合。

如果 $x,y\in2^I$ 满足 $\pi_J(x)=\pi_J(y)$，则对任意 $n\ge1$，任选包含 $x$ 的 $U\in\mathcal U_n$。由于这个柱的全部坐标都在 $J_n$ 中，$y$ 也属于它，因而
\[
 d(f(x),f(y))<2^{-n}.
\]
对所有 $n$ 成立，从而 $f(x)=f(y)$。所以 $h(\pi_J(x))=f(x)$ 定义良好，并因 $\pi_J$ 满射而定义在整个 $2^J$ 上。

坐标投影是连续开满射：基本开柱的投影仍是基本开柱，实际有取不到 $J$ 内的任何新限制，其他坐标任意补齐。因此它是商映射，而 $f=h\circ\pi_J$ 连续意味着 $h$ 连续。证毕。

## 3. 开满射的逆像保持 BP

**引理。** 若 $p:Y\to Z$ 是连续开满射，则每个在 $Z$ 具有 BP 的集合 $B$ 的逆像 $p^{-1}[B]$ 在 $Y$ 具有 BP。

**证明。** 对每个闭无处稠密集 $F\subseteq Z$，$p^{-1}[F]$ 连续闭。若其含非空开集 $O\subseteq Y$，则 $p[O]$ 为非空开集，且 $p[O]\subseteq F$，矛盾。因此 $p^{-1}[F]$ 也无处稠密。每个第一纲集都可覆盖于可数个闭无处稠密集，所以第一纲性的逆像仍是第一纲。

若 $B\triangle V$ 第一纲，其中 $V$ 开，则 $p^{-1}[V]$ 开，而且
\[
 p^{-1}[B]\triangle p^{-1}[V]=p^{-1}[B\triangle V]
\]
第一纲，给出结论。证毕。

## 4. 精确等价与对原问的反例

令 $\mathcal C=\{2^\kappa:\kappa\text{ 为基数}\}$。设 $A\subseteq X$ 为原文所说的任意 Polish 空间的子集。

若 $A$ 是 $\mathcal C$-universally Baire，取 $\kappa=\omega$ 立即有 $A$ 是 $\{2^\omega\}$-universally Baire。

反过来，如果 $A$ 是 $\{2^\omega\}$-universally Baire，给任意基数 $\kappa$ 和连续 $f:2^\kappa\to X$。按 §2 分解为 $h\circ\pi_J$，$J$ 可数。如果 $J$ 无限，则 $2^J$ 同胚于 $2^\omega$，所以 $h^{-1}[A]$ 有 BP。如果 $J$ 有限（包括空），$2^J$ 是有限离散空间（包括单点），每个子集都开，所以同样有 BP。最后由 §3，
\[
 f^{-1}[A]=\pi_J^{-1}[h^{-1}[A]]
\]
在 $2^\kappa$ 中具有 BP。于是
\[
 \boxed{
 A\text{ 是 }\mathcal C\text{-universally Baire}
 \quad\Longleftrightarrow\quad
 A\text{ 是 }\{2^\omega\}\text{-universally Baire}.
 }
\]
原文 Claim 4.7（第 13 页）已在任意 Polish 目标空间上证明 $\{2^\omega\}$-universally Baire 恰好等价于 compact metrizable-universally Baire。因此还得到：
\[
 \boxed{
 \{2^\kappa:\kappa\text{ 为基数}\}\text{-universally Baire}
 \quad=\quad
 \text{compact metrizable-universally Baire}.
 }
\]
这里右边是原作者已建立的等价；本稿证明的是加入任意不可数基数的立方体仍不能增强测试。

最后取 CH 下的 Sierpiński 集 $S\subseteq[0,1]$。按 Definition 及原文 Example 4.9（第 13–14 页），$S$ 是 Polish-universally Baire，从而是 $\{2^\omega\}$-universally Baire，却不是 compact-universally Baire。为明确与归属一致，原文的证明是：对任意连续 $g:Y\to[0,1]$，$Y$ Polish，取包含某个可数稠密子集的像的零测 $G_\delta$ 集 $N$，于是 $g^{-1}[N]$ 稠密 $G_\delta$，$S\cap N$ 可数而 $g^{-1}[S\setminus N]$ 第一纲。故 $g^{-1}[S]$ 有 BP。另一方面，Sierpiński 集非 Lebesgue 可测，而由原文 Theorem 5.1 与其引用的 Fremlin《Topological spaces after forcing》1C Proposition（原文参考文献 [15]），$[0,1]$ 中 compact-universally Baire 集必 Lebesgue 可测。因此 $S$ 不可能 compact-universally Baire。

故由本稿的立方体坍缩结论，
\[
 S\text{ 是 }\{2^\kappa:\kappa\text{ 为基数}\}\text{-universally Baire},
 \qquad S\text{ 不是 compact-universally Baire}.
\]
亦即
\[
 \boxed{\mathrm{ZFC}+\mathrm{CH}\ \vdash\
 \text{Question 14.9 的普遍等价存在反例}.}
\]
由于紧普遍 Baire 性蕴含任意紧立方体测试性的方向按定义恒成立，严格包含仅需这一个反例。

## 5. 范围和查重

- 结论精确涉及原题通常乘积拓扑；不能把它移用于开柱可固定任意 $<\kappa$ 坐标的拓扑。
- 若要求在 ZFC 不加入 CH 的每个模型中构造严格包含的见证，这是原文 Question 14.3 的更强任务；本稿不主张解决它或证明独立性双向。
- 原文 Claim 4.7 和 Example 4.9 明确归于 Elekes–Pálfy；连续映射依赖可数坐标是标准的紧性论证。本文提供其与原题 14.9 的连接及精确测试等价，不主张这些既有组成事实的新颖性。
- 2026-12-27 核查 arXiv 最新 v2 PDF，Question 14.9 仍明确列在第 49 页，未见可数坐标的归约；公开标题、编号、作者名、Cantor cube / universal Baireness 搜索、WRS 的论文和答案索引及目标仓库最新索引未显示本题的精确既有回答。公开 Hexagon/aiXiv 搜索无直接命中；Hexagon 站内又查 `universally Baire` 和 `2610.36265`，均 0 篇；`Cantor cube` 返回 2 篇，分别涉及无选择公理下模型存在性及连续统超空间，均非本题。本核查并非优先权保证。

**状态**：ZFC 中精确的测试坍缩证明完成；由此得到基于 CH 的完整否定反例。纸面证明，未做 Lean 形式化。
