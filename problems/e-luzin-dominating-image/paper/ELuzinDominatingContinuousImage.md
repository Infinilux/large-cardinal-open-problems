# 闭零测理想的 Luzin 集可有连续支配像

**纸面定理（ZFC + CH）**：存在 $\mathcal E$-Luzin 集 $X\subseteq2^\omega$ 与 Borel 映射 $f:2^\omega\to\omega^\omega$，使 $f|_X$ 连续且 $f[X]$ 在逐点序下共尾，因而在最终支配序 $\le^*$ 下也是支配族。

这给出 Aleksander Cieślak, *Combinatorics of translations of meager and closed measure zero sets*, [arXiv:2609.28669v1](https://arxiv.org/abs/2609.28669v1), 2026-09-23，Definition 5.1（第 29 页）、[Question 5.5（第 30 页）](https://arxiv.org/pdf/2609.28669v1#page=30) 原问的否定（一致性反例）。并且反例的限制映射实际上连续，因而也指出紧邻的 Lemma 5.4 在原文 Definition 5.3 的通常 Menger 意义下需要修正。

## 1. 原题及其范围

令 $\mu$ 为 Cantor 空间的公平硬币乘积概率测度，$\mathcal E$ 为由闭零测集生成的 $\sigma$-理想，即
\[
 A\in\mathcal E
 \iff \exists (F_i)_{i<\omega}\ 
 [\forall i\ (F_i\text{ 闭且 }\mu(F_i)=0),\quad
 A\subseteq\bigcup_iF_i].
\]
原文 Definition 5.1 称不可数的 $X\subseteq2^\omega$ 为 $\mathcal E$-Luzin 集，若对每个 $A\in\mathcal E$，$X\cap A$ 可数。原题 Question 5.5 问其任意 Borel 映射 $f:X\to\omega^\omega$ 的像是否一定不支配。

支配的标准含义是：$D\subseteq\omega^\omega$ 支配，当且仅当
\[
 \forall g\in\omega^\omega\ \exists d\in D\
 \forall^\infty n\ (g(n)\le d(n)).
\]
我们将在 CH 下构造更强的逐点支配像；原问题是普遍断言，故这个相对一致性的完整反例足以否定 ZFC 中必然成立的说法。不主张在 ZFC 下无需额外集合论假设即可存在这样的 Luzin 集，也不主张相反方向的独立性。

## 2. 一个共同的 Borel 映射及其每个支配锥

先在紧空间
\[
 C=(2^\omega)^\omega
\]
中工作，记 $\nu=\mu^\omega$。固定 $\omega\times\omega$ 与 $\omega$ 的双射重排二进制坐标，即给出从 $C$ 到 $2^\omega$ 的保测同胚。于是两边的闭零测集、生成的理想 $\mathcal E$、Borel 性和相对连续性完全一致。下文也以 $\mathcal E$ 表示 $C$ 上的闭零测理想。

对每个 $n<\omega$，选闭无处稠密集 $K_n\subseteq2^\omega$，满足
\[
 \mu(K_n)>1-2^{-n-2}.
\]
为明确其存在，枚举所有非空基本柱，在每个柱内取一个非空子柱，使被取子柱的测度之和严格小于 $2^{-n-2}$。这些子柱的并是稠密开集，测度小于 $2^{-n-2}$；取其补集即为所求 $K_n$。

令 $U_n=2^\omega\setminus K_n$，并设
\[
 G=\prod_{n<\omega} U_n\subseteq C.
\]
$G$ 是非空稠密 $G_\delta$ 集；它是零测集，因为 $G$ 包含在第 $n$ 个坐标属于 $U_n$ 的柱集中，而该柱测度 $\mu(U_n)<2^{-n-2}$ 趋于零。

对 $z\in U_n$ 定义自然数
\[
 h_n(z)=\min\{m<\omega:[z\upharpoonright m]\cap K_n=\varnothing\},
\]
其中 $[s]$ 是二进制有限串 $s$ 的基本柱。由于 $K_n$ 闭，最小值存在。因为 $K_n$ 非空，$h_n(z)\ge1$。若 $h_n(z)=m$，则 $[z\upharpoonright m]$ 内所有点均有同样最早脱离 $K_n$ 的前缀长度。因此 $h_n:U_n\to\omega$ 局部常值，特别连续。

定义
\[
 f(z)(n)=
 \begin{cases}h_n(z_n)&z=(z_i)_{i<\omega}\in G,\\
 0&z\notin G.
 \end{cases}
\]
在 $G$ 上的限制连续；它在整个 $C$ 上 Borel，因为 $G$ 是 Borel，限制连续，并在余集上为常值函数。

给定任意 $g\in\omega^\omega$，定义
\[
 V_{n,g}=\{z\in U_n:h_n(z)\ge g(n)\},
 \qquad B_g=\prod_{n<\omega}V_{n,g}.
\]
各 $V_{n,g}$ 是 $U_n$ 的开闭子集，从而是 $2^\omega$ 中的开集。它还是非空的，并满足
\[
 \tag{1} K_n\subseteq\overline{V_{n,g}}.
\]
事实上，给定 $z\in K_n$ 及其任意基本邻域 $[z\upharpoonright j]$，取 $m\ge\max\{j,g(n)\}$。因为 $K_n$ 无处稠密，柱 $[z\upharpoonright m]$ 中存在 $w\in U_n$。由于此柱包含 $K_n$ 的点 $z$，而 $w$ 的所有长度至多 $m$ 的前缀也包含 $z$，必有 $h_n(w)>m\ge g(n)$。因此邻域中有 $V_{n,g}$ 的点，证明 (1)，并由 $K_n\ne\varnothing$ 得其非空。

所以 $B_g$ 是非空 Polish 空间：它是 $C$ 中可数个坐标开性条件的交，即 $G_\delta$ 子集。且
\[
 B_g\subseteq G,\qquad
 \forall z\in B_g\ \forall n\ (f(z)(n)\ge g(n)).
\]

## 3. 关键：每个这样的支配锥都不是闭零测理想小集

证明更强的事实：$C$ 中任意闭零测集 $F$ 与 $B_g$ 的交在 $B_g$ 中无处稠密。

任取 $B_g$ 的非空相对开集 $W$。它包含非空基本相对开集
\[
 W_0=B_g\cap\prod_{n<\omega}O_n,
\]
其中 $O_n$ 为 Cantor 空间开集，有限多个坐标之外 $O_n=2^\omega$。令 $J$ 为这些有限受限制坐标的集合。每个 $n\in J$，$O_n\cap V_{n,g}$ 是非空开集，故测度严格为正。由 (1) 和积拓扑的闭包性质，
\[
 \overline{W_0}^{\,C}
 \ \supseteq\
 \prod_{n\in J}(O_n\cap V_{n,g})
 \times\prod_{n\notin J}K_n
\]
（按坐标位置排列）。确切地说，对右端任一点，任一限制有限坐标的基本邻域，都可在受限制坐标用 $O_n\cap V_{n,g}$ 内的点、其他受限坐标用 (1) 找到的 $V_{n,g}$ 点，并补齐未受限坐标，得到 $W_0$ 中的点。

右端 Borel 乘积集的测度为
\[
 \prod_{n\in J}\mu(O_n\cap V_{n,g})
 \cdot\prod_{n\notin J}\mu(K_n)>0.
\]
第一项是有限个正因子的积；第二项至少为
\[
 1-\sum_{n\notin J}2^{-n-2}\ \ge\ 1/2
\]
（有限积使用 $(1-a)(1-b)\ge1-a-b$，再取递减极限）。从而任何非空相对开片 $W$ 在 $C$ 中的闭包具有正测度。

若闭零测集 $F$ 的相对交 $F\cap B_g$ 在 $B_g$ 有非空内点，则有上述 $W_0\subseteq F$，由 $F$ 闭得 $\overline{W_0}^{\,C}\subseteq F$，与正测度矛盾。因此 $F\cap B_g$ 在 $B_g$ 中闭且内点为空，即无处稠密。

现在若 $B_g\in\mathcal E$，便可将其覆盖于可数多个闭零测集之并。但这些闭零测集在非空 Polish 空间 $B_g$ 内的交均无处稠密，违反 Baire 范畴定理。所以
\[
 \boxed{\forall g\in\omega^\omega\quad B_g\notin\mathcal E.}
\]
同时 $B_g\subseteq G$ 且 $G$ 零测，这并不矛盾：闭零测理想严格包含于零测理想。其关键是 $B_g$ 在相对拓扑中每个非空开片的**环境闭包**具有正测度，而非 $B_g$ 本身正测度。

## 4. CH 对角选点：得到原定义的 Luzin 集和支配像

现在假设 CH，即 $2^{\aleph_0}=\aleph_1$。

由于闭集可由可数基本开集编码，$C$ 中闭零测集至多连续统多个。枚举所有闭零测集为 $(F_\xi)_{\xi<\omega_1}$，允许重复；并枚举全体 $\omega^\omega$ 为 $(g_\xi)_{\xi<\omega_1}$。

以递归构造互异点 $(z_\xi)_{\xi<\omega_1}$，使
\[
 z_\xi\in
 B_{g_\xi}\setminus
 \left(\ \bigcup_{\eta\le\xi} F_\eta\
             \cup\{z_\eta:\eta<\xi\}\right).
\]
每个阶段 $\xi<\omega_1$ 的被排除部分属于 $\mathcal E$：前一并是可数闭零测集并，后一集合为可数个单点并，而每个单点闭零测。由 §3 的 $B_{g_\xi}\notin\mathcal E$，所需差集非空，故在 ZFC 中可以完成整个递归。

令 $X=\{z_\xi:\xi<\omega_1\}$。显然 $X$ 不可数，且 $|X|=\aleph_1=2^{\aleph_0}$。固定 $\eta<\omega_1$，对所有 $\xi\ge\eta$ 有 $z_\xi\notin F_\eta$。于是 $X\cap F_\eta$ 可数。再由 $\mathcal E$ 中每一集包含在可数个这样的闭零测集的并中，$X\cap A$ 对每个 $A\in\mathcal E$ 均可数。这精确验证原文 Definition 5.1。

另一方面，任给 $g\in\omega^\omega$，取 $\xi$ 使 $g=g_\xi$。由 $z_\xi\in B_{g_\xi}$ 有
\[
 \forall n<\omega\quad g(n)\le f(z_\xi)(n).
\]
故 $f[X]$ 逐点支配全体 $\omega^\omega$，尤其是最终支配族。同时 $X\subseteq G$，所以 $f|_X$ 连续；借保测同胚将 $X$ 和 $f$ 搬回 $2^\omega$ 即得定理。

## 5. 与原文的精确关系及核查

1. Question 5.5 允许 Borel 映射 $X\to\omega^\omega$，本反例不仅相对 Borel，而且来源于整个 Cantor 空间上的 Borel 映射。
2. 原文 Definition 5.3 将 Menger 性表述为任意连续映射 $X\to\omega^\omega$ 的像不支配。文中 Lemma 5.4 的证明却从一个在整个 Cantor 空间定义的连续映射 $2^\omega\to\omega^\omega$ 出发。在紧 Cantor 空间上连续映射的像本来就是紧集，因此逐坐标有界；一般相对连续映射未必有这种连续扩张。这里 $f|_X$ 连续且支配，确切地反驳了通常 Menger 定义下的 Lemma 5.4 的普遍断言。它不反驳那个仅涉及整个 Cantor 空间连续映射的较弱、平凡陈述。
3. 这并不自动反驳后续 Theorem 5.6（每个 $\mathcal E$-Luzin 集属于 $\mathcal E^*$）。该定理的独立证明需要单独核对；本稿仅主张 Question 5.5 的否定和 Lemma 5.4 所述 Menger 性的反例。
4. 本证明是 ZFC + CH 定理；CH 与 ZFC 相对一致，故若 ZFC 一致，Question 5.5 的普遍肯定不是 ZFC 定理。
5. 2026-12-27 核查源 arXiv v1、原题编号、作者及 $\mathcal E$-Luzin / Borel-Menger 关键词的公开文献，及 World Research State 公开论文、答案索引。未找到此具体反例或原题的精确既有解答；这是有限范围的查重而非优先权或同行评审保证。

**状态**：完整纸面反例，未做 Lean 形式化。
