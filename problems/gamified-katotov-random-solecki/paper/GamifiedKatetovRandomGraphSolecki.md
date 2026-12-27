# 游戏化 Katětov 序中的随机图理想严格低于 Solecki 理想

**原题**：Takayuki Kihara 与 Ming Ng, *The Game-Theoretic Katětov Order and Idealised Effective Subtoposes*, [arXiv:2602.08138v2](https://arxiv.org/abs/2602.08138v2)，[§7.1, Problem 5，第49页](https://arxiv.org/pdf/2602.08138v2#page=49)，在普通的随机图理想 $\mathcal R$ 与 Solecki 理想 $\mathcal S$ 的 Katětov 比较之外，明确询问 $\mathcal R\le^\circ_{\rm LT}\mathcal S$ 是否成立。

原文引用的经典问题出自 Michael Hrušák, *Katětov order on Borel ideals*, Arch. Math. Logic 56 (2017), 831–847, [DOI 10.1007/s00153-017-0543-x](https://doi.org/10.1007/s00153-017-0543-x)，[公开作者稿 §5 Question 5.5，第16页](https://www.matmor.unam.mx/~michael/preprints_files/KatetovBaumgartner.pdf#page=16)。注意 2026 文献所写的 Hru17 Question 5.4 是编号误差；2017 文献的普通 $\mathcal R\le_K\mathcal S$ 实际列为 Question 5.5。

**结论（ZFC）**：

\[
 \boxed{\mathcal R\equiv^\circ_{\rm LT}\mathrm{Fin}
           <^\circ_{\rm LT}\mathcal S.}
\]

因此肯定回答 Problem 5 的游戏化子问题，且证明比较严格。并不声称解决 2017 的普通 Katětov 比较 $\mathcal R\le_K\mathcal S$。

正向比较由旧文献已知的 $\mathcal R\le_K\mathrm{ED}\le_K\mathrm{Fin}\otimes\mathrm{Fin}$ 与 2026 作者已知的 Fubini 平方坍缩立即推出；下面仍给出直接两层构造以便核验。这些已知事实不主张新颖性。反向分离通过良基运算树上的测度下界给出，是本稿的主要额外论证。

## 1. 原定义

令 $G$ 是定义在 $\omega$ 上的 Rado 随机图。随机图理想 $\mathcal R$ 由该图的所有齐次顶点集（团与独立集）生成，即所有能够被有限多个齐次集覆盖的子集。

令 $\mu$ 为 Cantor 空间 $2^\omega$ 的标准 Haar 概率测度。Solecki 理想的底层是可数集

\[
 \Omega=\{U\in\operatorname{Clopen}(2^\omega):\mu(U)=1/2\}.
\]

对每个 $x\in2^\omega$，定义 $I_x=\{U\in\Omega:x\in U\}$，则

\[
 \mathcal S=\{X\subseteq\Omega:\exists F\in[2^\omega]^{<\omega}\ 
 X\subseteq\bigcup_{x\in F}I_x\}.
\]

以上两个定义均可逐项核对于 Hrušák 2017 作者公开稿第 2 节第 4 页。底层 $\Omega$ 的确是 measure **恰等于** $1/2$ 的 clopen，而非不加测度限制的 clopen。

有限个点不能击中所有 $U\in\Omega$：给定有限 $F$，选择 $n$ 使 $2^{n-1}\ge|F|$，从长度 $n$ 的二进制开柱中选 $2^{n-1}$ 个与 $F$ 不交的开柱，取并就是反例。因此 $\mathcal S$ 适当，且含有限集（每个 $U\in\Omega$ 非空）。$\mathcal R$ 也适当，且含有限集。适当性亦可从随机图扩张性质看出：对于假设覆盖整个图的有限多个无限齐次集，分别挑不同代表点；要求新顶点对每个代表点采取与该齐次集相反的邻接关系，且避开有限齐次集的有限并。由随机图扩张性质存在这样的顶点，却不属于任何上述齐次集，矛盾。

对理想 $\mathcal I$，$\mathcal I^*$ 表示其对偶滤子。按 Kihara–Ng 2026 Definitions 3.8、3.9、Remark 3.10，给定两个可数基底上的理想，以固定双射将基底识别为 $\omega$ 后，游戏化归约 $\mathcal I\le^\circ_{\rm LT}\mathcal J$ 指存在固定部分连续函数 $\Phi:\subseteq\omega^\omega\to\omega$，对每个 $A\in\mathcal I^*$，有非空的 $\mathcal J^*$-branching 树 $T_A\subseteq\omega^{<\omega}$，使 $[T_A]\subseteq\operatorname{dom}(\Phi)$ 且 $\Phi[[T_A]]\subseteq A$。Branching 指包括根在内的每个节点的即时后继索引集均属于该滤子。对于 $\Omega$ 等具体可数基底，输出直接取对应的元素。

## 2. 正向比较：随机图理想处于最小真理想的游戏化类

记

\[
 \mathcal D=\mathrm{Fin}\otimes\mathrm{Fin}
 =\{B\subseteq\omega^2:\{i:B_i\text{ 无限}\}\text{ 有限}\}.
\]

Hrušák 2017 第 2 节第 6 页已明确给出 $\mathcal R\le_K\mathrm{ED}$ 和 $\mathrm{ED}\le_K\mathcal D$，其中 ED 是由有限纵行并及每行大小有一致有限上界的集生成的理想。故 $\mathcal R\le_K\mathcal D$ 是旧结论。

直接验证如下。给 $\omega^2$ 上的不同点 $(i,m),(j,n)$ 定义邻接，当且仅当 $i=j$。于是该图是可数多个互不连通的无限团之并。将它诱导嵌入 Rado 图：沿 $\omega^2$ 的固定枚举，每当要新增一个点时，其对前已嵌入有限多个点所要求的邻接与非邻接关系由 Rado 扩张性质实现；递归选一个新的顶点即可。记所得嵌入为 $e:\omega^2\to\omega$。

任意 Rado 齐次集 $C$ 的逆像 $e^{-1}[C]$ 是上述图中的齐次集，或者包含在单独一行（团），或者每行至多一项（独立集）。两种情形均属于 $\mathcal D$。有限并仍属于 $\mathcal D$，故每个 $C\in\mathcal R$ 的逆像属于 $\mathcal D$。

更直接地，用固定函数 $\Phi(x)=e(x(0),x(1))$ 见证 $\mathcal R\le^\circ_{\rm LT}\mathrm{Fin}$。给 $A\in\mathcal R^*$，有 $B=e^{-1}[A]\in\mathcal D^*$，于是 $E=\{i:B_i\text{ 余有限}\}$ 余有限。选择第一层允许的索引为 $E$，第二层在 $i\in E$ 后允许的索引为 $B_i$，此后允许所有自然数。得到合法的余有限-branching 树，且所有输出都在 $A$ 中。

另一方面，由 $\mathrm{Fin}\subseteq\mathcal R$ 可取恒等函数见证 $\mathrm{Fin}\le_K\mathcal R$，从而 $\mathrm{Fin}\le^\circ_{\rm LT}\mathcal R$。因此

\[
 \mathcal R\equiv^\circ_{\rm LT}\mathrm{Fin}.
\]

任意 $\Omega$ 与 $\omega$ 的固定双射都把有限子集送到有限子集，因此从 $\mathrm{Fin}$ 至 $\mathcal S$ 有一次询问归约。于是已得 $\mathcal R\le^\circ_{\rm LT}\mathcal S$，亦可直接将上述余有限-branching 树用于 $\mathcal S^*$，因为它包含所有余有限集合。

## 3. 反向比较：任意有限查询仍不能实现 Solecki 滤子的点回避

以下证明 $\mathcal S\not\le^\circ_{\rm LT}\mathrm{Fin}$。反设存在固定部分连续函数

\[
 \Psi:\subseteq\omega^\omega\longrightarrow\Omega
\]

见证此归约。按原文 Convention 2.5，将 $\Psi$ 用固定反链 $\Delta\subseteq\omega^{<\omega}$ 与叶输出函数 $a:\Delta\to\Omega$ 表示：无限串 $p$ 属于定义域恰好当它延伸某个 $d\in\Delta$，此时 $\Psi(p)=a(d)$。

首先对于全部输出集 $\Omega\in\mathcal S^*$，取见证树 $T_0$，其每个节点的后继索引集余有限，且 $[T_0]\subseteq\operatorname{dom}(\Psi)$。在首次出现输出反链时截断：

\[
 S_0=\{s\in T_0:\nexists d\in\Delta\ (d\subsetneq s)\}.
\]

这是一棵非空前缀闭合的良基树。其叶精确为 $T_0\cap\Delta$，非叶保持 $T_0$ 的全部即时后继，故后继索引集余有限。如果 $S_0$ 有无限枝 $p$，则 $p\in[T_0]$ 却缺少任何 $\Delta$ 前缀，与定义域条件矛盾。

对 $S_0$ 每个节点 $s$，沿良基树由叶向上递归定义一个 Cantor 空间的 Borel 集 $E_s$：

- 若 $s$ 为叶，令 $E_s=a(s)$，故 $\mu(E_s)=1/2$。
- 若 $s$ 非叶，记 $J_s=\{n:s^\frown n\in S_0\}$，令

\[
 E_s=\bigcap_{m<\omega}\bigcup_{\substack{n\in J_s\\n\ge m}}E_{s^\frown n}.
 \tag{1}
\]

即 $x\in E_s$ 当且仅当有无限多个即时后继的 $E$ 集包含 $x$。

对每个节点 $s$，归纳得到 $E_s$ 为 Borel 集且 $\mu(E_s)\ge1/2$：叶处已知；非叶处 (1) 是可数 Borel 运算，每个尾并包含至少一个 $E_{s^\frown n}$（因为 $J_s$ 余有限），因此尾并测度至少 $1/2$。尾并是随 $m$ 递增而递减的集合列；由概率测度从上连续性，其交的测度至少 $1/2$。良基递归允许任意可数秩，不要求树具有统一有限高度。

特别取一个 $x\in E_{\varnothing}$。令 $A=\Omega\setminus I_x$，它属于 $\mathcal S^*$。假设的归约为 $A$ 给出另一棵余有限-branching 树 $T_1$，所有无限枝均定义且输出不含 $x$。

考察 $R=S_0\cap T_1$。它非空；对每个共同的非叶（就 $S_0$ 而言）节点，其即时后继索引集是两个余有限集之交，仍余有限。因而不产生新叶，$R$ 的全部叶均为 $S_0$ 的叶。

从根开始，已知 $x\in E_{\varnothing}$。若当前节点 $s\in R$ 不是叶，并且 $x\in E_s$，按 (1)，有无限多个 $n\in J_s$ 使 $x\in E_{s^\frown n}$。它们必与 $R$ 的余有限后继索引集相交。取最小共同索引，沿这样的后继继续；因为 $S_0$ 良基，必须有限步到达某个叶 $d\in R$。全程保持 $x\in E_s$，尤其

\[
 x\in E_d=a(d).
\]

但该叶属于 $T_1\cap\Delta$，可以在 $T_1$ 中递归取最小后继，将它延伸成无限枝 $p$。由有限输出反链，$\Psi(p)=a(d)$，它含 $x$，所以 $\Psi(p)\in I_x$。这与 $\Psi[[T_1]]\subseteq\Omega\setminus I_x$ 矛盾。

由此

\[
 \boxed{\mathcal S\not\le^\circ_{\rm LT}\mathrm{Fin}.}
\]

这里关键是对第一棵实际良基树 $S_0$ 一次性构造所有 $E_s$，之后选定**同一个**阻碍点 $x$；任意为该点回避目标选出的另一棵合法树，都必须在与 $S_0$ 的交树内碰到含 $x$ 的输出。不是仅仅阻止某棵特定候选树或固定有限查询深度。

## 4. 结论及先案

原作者的游戏化 Katětov 关系是预序（2026 文献 Theorem A，§3 的总结定理亦明确陈述）。由于 $\mathcal R\equiv^\circ_{\rm LT}\mathrm{Fin}$，若 $\mathcal S\le^\circ_{\rm LT}\mathcal R$，则由传递性得到 $\mathcal S\le^\circ_{\rm LT}\mathrm{Fin}$，与 §3 冲突。

故

\[
 \boxed{\mathcal R<^\circ_{\rm LT}\mathcal S.}
\]

- 此处严格性是游戏化关系的严格性。经典 $\mathcal R\le_K\mathcal S$ 不由此推出。问题中的普通 Katětov 子问保持未答。
- Hrušák 2017 已明确给出 $\mathcal R\le_K\mathrm{ED}\le_K\mathrm{Fin}\otimes\mathrm{Fin}$；2026 原文已明确给出游戏化 Fubini 平方坍缩。正向回答是这些已知结果的直接应用；本稿额外给出单独的、对任意良基查询树有效的反向分离。与旧文献关于 Solecki 理想的 Fatou/Fubini 性质的思想相容，但不能只用一次询问的 Fubini 障碍来代替这里的良基树证明。
- 截至 2026-12-27，核对 2026-10-22 最新 v2 仍列出 Problem 5，核对 Hrušák 2017 的原定义、经典比较和实际原问题编号。作者后续 arXiv:2605.21473v1 的 Ramsey-like 部分主要处理 Hindman/Ramsey 理想，不是这里的 Rado 齐次集理想 $\mathcal R$ 与 Solecki 理想比较。以原作者、Problem 5、random graph/Solecki、gamified Katětov、arXiv 编号进行公开检索，WRS 论文及题目索引、公开 Hexagon/aiXiv 搜索无精确已答结果；Hexagon 站内独立核查 Solecki ideal、Solecki Katetov、gamified、2602.08138 均无匹配；random graph ideal 返回一篇不相干的分数染色论文。正向推论完全来自已知构件，所以不以缺少显式先案作为绝对新颖性主张。
