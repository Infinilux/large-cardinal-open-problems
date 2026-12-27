# 游戏化 Katětov 序中调和可和理想严格低于零密度理想

**原题**：Takayuki Kihara 与 Ming Ng, *The Game-Theoretic Katětov Order and Idealised Effective Subtoposes*, [arXiv:2602.08138v2](https://arxiv.org/abs/2602.08138v2)（2026-10-22），[§7.1, Problem 6 的具体检验题，第49页](https://arxiv.org/pdf/2602.08138v2#page=49)：游戏化 Katětov 序中是否仍有 $\mathrm{Den}_0\not\le^\circ_{\rm LT}\mathrm{Sum}_{1/n}$？

同一作者的后续论文 *The Gamified Katětov Order is not linear (in fact, very much not so)*, [arXiv:2605.21473v1](https://arxiv.org/abs/2605.21473v1)，[Discussion 2.9，第11页](https://arxiv.org/pdf/2605.21473v1#page=11)，明确仍将严格比较 $\mathrm{Sum}_{1/n}<^\circ_{\rm LT}\mathrm{Den}_0$ 作为待解决目标，并提出经中间可和理想的一条可能路径。

**结论**：ZFC 中直接证明

\[
 \boxed{\mathrm{Sum}_{1/n}<^\circ_{\rm LT}\mathrm{Den}_0.}
\]

因此完整回答 Problem 6 中的具体问题，并达到后续论文 Discussion 2.9 指明的目标。无需中间可和理想。事实上，负向分离对任意可和理想都成立。以下给出自足证明，而非只使用普通 Katětov 序中的已知非归约。

## 1. 原定义

设 $\omega=\{0,1,\ldots\}$，

\[
 \mathcal Z=\{H\subseteq\omega:\lim_{N\to\infty}|H\cap[0,N)|/N=0\},\qquad
 \mathcal I_w=\{B\subseteq\omega:\sum_{n\in B}w_n<\infty\},
\]

其中 $0\le w_n<\infty$ 且 $\sum_n w_n=\infty$。原文的调和可和理想取 $w_0=0$、$w_n=1/n$（$n\ge1$）；后续文献用 $1/(n+1)$，得到同一个理想。记任意理想 $\mathcal I$ 的对偶滤子为 $\mathcal I^*=\{\omega\setminus B:B\in\mathcal I\}$。

依据原文 Definition 3.9 和 Remark 3.10，$\mathcal Z\le^\circ_{\rm LT}\mathcal I_w$ 当且仅当存在一个**固定**的部分连续函数

\[
 \Phi:\subseteq\omega^\omega\longrightarrow\omega
\]

使得对每个 $A\in\mathcal Z^*$，都有一棵非空的 $\mathcal I_w^*$-branching 树 $T_A\subseteq\omega^{<\omega}$，满足 $[T_A]\subseteq\operatorname{dom}(\Phi)$ 且 $\Phi[[T_A]]\subseteq A$。Branching 指包括根在内的每个节点都具有一个属于 $\mathcal I_w^*$ 的即时后继索引集（Definition 3.8）。

原文 Convention 2.5 允许用固定的有限代表来描述 $\Phi$：存在一个有限串反链 $\Delta\subseteq\omega^{<\omega}$ 及标记函数 $a:\Delta\to\omega$，定义域是各 $[s]$（$s\in\Delta$）之并；当 $s\subseteq x$ 且 $s\in\Delta$ 时，$\Phi(x)=a(s)$。若从更一般的相对定义域连续性出发，也可取满足输出在定义域上恒定的最短基本柱，扩展到柱上；本证明直接使用原文的有限代表。

## 2. 两个初等引理

### 引理 1（正权重可以聚集到零密度集）

设 $J\subseteq\omega$ 满足 $\sum_{i\in J}w_i=\infty$，$b:J\to\omega$ 为任意映射。则存在 $H\in\mathcal Z$，使

\[
 \sum_{\substack{i\in J\\b(i)\in H}}w_i=\infty.
\]

**证明。** 设 $v_n=\sum_{i\in J,\ b(i)=n}w_i$。若某 $v_n=\infty$，直接取 $H=\{n\}$。否则 $v_n$ 均有限，且 $\sum_n v_n=\infty$。

递归取互相不交、向右递增的有限整数区间 $[L_k,R_k)$，$k\ge1$。在前 $k-1$ 个区间中选出的有限点集记为 $H_{<k}$。选取 $L_k>R_{k-1}$（第一步无需该限制）且

\[
 L_k\ge k,\qquad |H_{<k}|/L_k\le1/k.
\]

然后，由每个有限起点后的权重和仍为无穷，选取有限 $R_k>L_k$ 使 $\sum_{L_k\le n<R_k}v_n\ge k$。将此区间按模 $k$ 的余数分成 $k$ 部分，从中选权重和最大的部分 $H_k$，于是 $\sum_{n\in H_k}v_n\ge1$。

令 $H=\bigcup_{k\ge1}H_k$。权重和发散。对 $L_k\le N\le R_k$，

\[
 \frac{|H\cap[0,N)|}{N}
 \le\frac{|H_{<k}|}{L_k}+\frac{N-L_k}{kN}+\frac1N
 \le\frac3k.
\]

在 $R_k\le N<L_{k+1}$ 的空隙中，分子固定，因此比值不超过 $N=R_k$ 时的上界。故 $H\in\mathcal Z$。利用非负项求和的可交换性，

\[
 \sum_{\{i\in J:b(i)\in H\}}w_i=\sum_{n\in H}v_n=\infty.
\]

证毕。

### 引理 2（零密度理想的 P 性）

每个可数族 $H_i\in\mathcal Z$，$i\ge1$，都有 $H\in\mathcal Z$ 使所有 $H_i\setminus H$ 有限。

**证明。** 对每个 $k\ge1$ 选严格递增的自然数 $N_k$，使得对所有 $N\ge N_k$，

\[
 \big|\big(\bigcup_{i\le k}H_i\big)\cap[0,N)\big|/N\le1/k.
\]

这可能，因为有限多个零密度集的并仍为零密度集。令 $H=\bigcup_{i\ge1}(H_i\setminus[0,N_i))$。若 $N_k\le N<N_{k+1}$，则 $H\cap[0,N)\subseteq\bigcup_{i\le k}H_i$，因此密度比例不超过 $1/k$。由定义又有 $H_i\setminus H\subseteq[0,N_i)$。证毕。

## 3. 良基树上的迭代理想

设 $S\subseteq\omega^{<\omega}$ 非空、前缀闭合、无无限枝；每个非叶节点 $s$ 的即时后继索引集

\[
 J_s=\{n:s^\frown n\in S\}
\]

属于 $\mathcal I_w^*$。记 $L_s$ 为 $S$ 中延伸 $s$ 的全部叶（包括 $s$ 本身，如果它是叶）。沿良基树递归定义 $L_s$ 上的适当理想：

- 若 $s$ 为叶，令 $\mathcal J_s=\{\varnothing\}$。
- 若 $s$ 非叶，令

\[
 X\in\mathcal J_s\quad\Longleftrightarrow\quad
 \big\{n\in J_s:X\cap L_{s^\frown n}\notin\mathcal J_{s^\frown n}\big\}\in\mathcal I_w
 \qquad(X\subseteq L_s).
\]

定义为适当理想能够由归纳验证：空集和子集闭合立即成立，两个集合的并之正截面必来自至少一个原集合的正截面，因此有限并闭合；全集 $L_s$ 的正截面索引集为 $J_s$，它属于 $\mathcal I_w^*$ 而不属于适当理想 $\mathcal I_w$。叶处也显然适当。对 $X\subseteq L_s$，称 $X$ 正若 $X\notin\mathcal J_s$，称 $X$ 大若 $L_s\setminus X\in\mathcal J_s$。

**子树性质。** 若 $S'\subseteq S$ 是一棵非空树，且其叶全为 $S$ 的叶，其每个非叶的即时后继集属于 $\mathcal I_w^*$，则 $S'$ 的叶集在根理想中是大的。

证明：对从 $S'$ 任一包含的节点出发的叶集作良基归纳。叶处是全集；非叶 $s$ 处，所有保留的即时后继截面均为大，故其补截面为小。未保留的即时后继索引包含在 $S'$ 后继集合的补集中，后者在 $\mathcal I_w$ 中。按递归定义，叶集之补属于 $\mathcal J_s$。于是根处成立。

## 4. 核心引理：每种叶标记均能捕获零密度正集

**引理 3。** 对任意 $S$ 如上，任意叶标记 $a:L_{\varnothing}\to\omega$，以及任意节点 $s\in S$，存在 $H\in\mathcal Z$，使 $L_s\cap a^{-1}[H]\notin\mathcal J_s$。

**证明。** 沿 $S$ 良基归纳。叶处取其单独标记组成的单点集。

现考虑非叶 $s$，记 $J=J_s$。将即时后继分成两类：令

\[
 J_{\rm at}=\{n\in J:\exists m\in\omega\quad
 L_{s^\frown n}\cap a^{-1}[\{m\}]\notin\mathcal J_{s^\frown n}\}.
\]

**情形 I：** $J_{\rm at}\notin\mathcal I_w$。对其中每个 $n$ 选择最小的一个满足上式的 $m=b(n)$。由引理 1，存在 $H\in\mathcal Z$，使 $K=\{n\in J_{\rm at}:b(n)\in H\}\notin\mathcal I_w$。对每个 $n\in K$，$L_{s^\frown n}\cap a^{-1}[H]$ 包含相应的单点标记正截面，故仍正。于是 $L_s\cap a^{-1}[H]\notin\mathcal J_s$。

**情形 II：** $J_{\rm at}\in\mathcal I_w$。令 $J_{\rm df}=J\setminus J_{\rm at}$，由于 $J\in\mathcal I_w^*$，故 $J_{\rm df}\in\mathcal I_w^*$，特别是正。并且对每个 $n\in J_{\rm df}$ 和每个有限 $F\subseteq\omega$，有

\[
 L_{s^\frown n}\cap a^{-1}[F]\in\mathcal J_{s^\frown n}.
\]

理由：按 $J_{\rm df}$ 定义每个单点的逆像截面都小，然后用理想有限并闭合。

对每个 $n\in J_{\rm df}$，应用归纳假设得到 $H_n\in\mathcal Z$，使 $L_{s^\frown n}\cap a^{-1}[H_n]\notin\mathcal J_{s^\frown n}$。由引理 2 取统一的 $H\in\mathcal Z$，满足每个 $H_n\setminus H$ 有限。此时对于每个 $n\in J_{\rm df}$，

\[
 L_{s^\frown n}\cap a^{-1}[H_n\setminus H]\in\mathcal J_{s^\frown n}.
\]

从理想正集中删去理想小集仍然正（否则用有限并恢复原集合，会违反正性）。因此 $L_{s^\frown n}\cap a^{-1}[H_n\cap H]$ 正，进而 $L_{s^\frown n}\cap a^{-1}[H]$ 正。根据递归定义，由于所有 $J_{\rm df}$ 中的即时后继均产生正截面，且 $J_{\rm df}\notin\mathcal I_w$，得到 $L_s\cap a^{-1}[H]\notin\mathcal J_s$。

两情形穷尽，证毕。

## 5. 排除游戏化归约

反设 $\mathcal Z\le^\circ_{\rm LT}\mathcal I_w$，固定其见证 $\Phi$、有限代表 $a:\Delta\to\omega$。首先对 $A=\omega\in\mathcal Z^*$ 取原定义的见证树 $T_0$。将 $T_0$ 在首次遇到 $\Delta$ 时停止，即定义

\[
 S=\{s\in T_0:\text{没有任何 }d\in\Delta\text{ 是 }s\text{ 的严格前缀}\}.
\]

$S$ 非空且前缀闭合；其每个非叶节点不是 $\Delta$ 中的节点，所以保留了 $T_0$ 的全部即时后继，后继集属于 $\mathcal I_w^*$。反之，如果节点不属于 $\Delta$，也无 $\Delta$ 严格前缀，则它保留全部即时后继，所以不可能是叶。于是 $S$ 的叶精确为 $T_0\cap\Delta$。若 $S$ 有无限枝 $x$，则 $x\in[T_0]$，但没有任何 $\Delta$ 前缀（否则其后任何严格延伸都不属于 $S$），从而 $x\notin\operatorname{dom}(\Phi)$，矛盾。故 $S$ 是上述良基树。（若空串已是定义输出的节点，$S$ 仅含根，证明同样成立。）

将 $a$ 限制到 $S$ 的叶，应用引理 3，取 $H\in\mathcal Z$ 使

\[
 X=a^{-1}[H]\cap L_{\varnothing}\notin\mathcal J_{\varnothing}.
\]

现在令 $A=\omega\setminus H$，它属于 $\mathcal Z^*$。如果固定 $\Phi$ 的原归约成立，则存在另一个 $\mathcal I_w^*$-branching 树 $T_1$ 满足 $[T_1]\subseteq\operatorname{dom}(\Phi)$ 且 $\Phi[[T_1]]\subseteq\omega\setminus H$。

取 $S'=S\cap T_1$。两树都含根，所以此交非空。对于属于 $S'$ 而不是 $S$ 叶的任意节点，两个即时后继集均属于对偶滤子 $\mathcal I_w^*$；其交也属于滤子，因而非空。这些节点不成为新叶。故 $S'$ 中的叶均为 $S$ 叶，且 $S'$ 满足 §3 的子树性质。

任给 $S'$ 的叶 $d$，它属于 $T_1\cap\Delta$。其在 $T_1$ 中有无限延伸 $x$：因为 $T_1$ 的每个节点有非空后继，可以每步递归地选最小后继。于是 $\Phi(x)=a(d)\in\omega\setminus H$。也就是说 $S'$ 的叶集 $Y$ 与 $X$ 不交。但 $Y$ 在 $\mathcal J_{\varnothing}$ 中为大，因此 $X\subseteq L_{\varnothing}\setminus Y\in\mathcal J_{\varnothing}$，矛盾。

结论：

\[
 \boxed{\text{对每个非平凡可和理想 }\mathcal I_w,
       \quad\mathcal Z\not\le^\circ_{\rm LT}\mathcal I_w.}
\]

## 6. 调和情形的严格比较

对调和权重，$\mathrm{Sum}_{1/n}\subseteq\mathrm{Den}_0$。事实上，若 $\sum_{n\in B,\ n>0}1/n<\infty$，给任意 $\epsilon>0$，取 $M$ 使 $\sum_{n\in B,\ n\ge M}1/n<\epsilon$。对于 $N>M$，

\[
 \frac{|B\cap[0,N)|}{N}\le \frac M N+
                  \sum_{n\in B,\ M\le n<N}\frac1n
 \le M/N+\epsilon.
\]

所以 $B$ 零密度。对偶滤子的包含式为 $\mathrm{Sum}_{1/n}^*\subseteq\mathrm{Den}_0^*$。于是可直接用第一项选择函数 $\Phi(x)=x(0)$ 见证 $\mathrm{Sum}_{1/n}^*\le^\circ_{\rm LT}\mathrm{Den}_0^*$：对任意 $A\in\mathrm{Sum}_{1/n}^*$，选择所有第一项在 $A$ 内而之后任意的树，它的根后继索引集为 $A\in\mathrm{Den}_0^*$，其他节点的后继索引集为 $\omega$。

这就是游戏化序的正向比较，与 §5 的反向非归约合起来得到严格不等式。

更一般的正向比较 $\mathcal I_w\le_K\mathrm{Den}_0$ 由后续原文 Theorem 2.8 所引用的 Hrušák–Hernández-Hernández [HHH07, Proposition 3.5] 已知；本稿不需要该一般正向结论来回答 Problem 6，也不声称已有正向比较的新颖性。

## 7. 查重与范围

- 本稿解的是 2026 原文 Problem 6 明确的 concrete test case，及后续 Discussion 2.9 中明确追求的严格比较；未宣称一并回答 Problem 6 关于所有其他理想的开放研究纲领，也未回答 Discussion 2.9 中某个特定中间可和理想是否存在的独立比较问题。
- 证明允许任意固定有限代表和任意良基高度，且任何针对目标集合选出的合法树都必须在同一固定代表下输出。这是游戏化序的要求，不能用只阻止单次询问的普通 Katětov 非归约代替。
- 已核对 2026-10-22 的原论文最新版 v2（Problem 6 保留）及同作者 2026-05-20 后续 arXiv:2605.21473v1（Discussion 2.9 仍明确该目标）。2026-12-27 公开论文和作者页面检索、WRS 论文与问题索引、公开 Hexagon/aiXiv 检索及本仓库索引未发现这项确切游戏化分离已有答案；Hexagon 站内独立复核 gamified Katetov、Katětov、2602.08138、2605.21473 均无匹配；Kihara、summable ideal 与 density zero 返回的作品未见同题。引理 1 和引理 2 属于初等已知风格的事实；本文的新证法在于将它们合用于任意良基可和 Fubini 树，并用同一首次输出反链排除全部合法后续树。检索结果不保证历史优先权。
