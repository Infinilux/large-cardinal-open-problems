# 不用选择公理的游戏化 Katětov 序与 Tukey 序不可比证明

**原题**：Takayuki Kihara 与 Ming Ng, *The Game-Theoretic Katětov Order and Idealised Effective Subtoposes*, [arXiv:2602.08138v2](https://arxiv.org/abs/2602.08138v2)，[§7.1, Problem 4，第49页](https://arxiv.org/pdf/2602.08138v2#page=49)：给出游戏化 Katětov 序与 Tukey 序不可比的构造性证明。

原文 Theorem 4.5 在 ZFC 中证明两个方向的不可比；[Discussion 4.10，第27页](https://arxiv.org/pdf/2602.08138v2#page=27) 明确把问题解释为能否在 ZF 中（不使用选择公理）证明该定理。作者的原第二个分离结果使用超滤子的基数计数论证，并指出需寻找不同证明。

**结论（ZF）**：以下两个明确的理想对及其对偶滤子，完整满足原 Theorem 4.5 两项要求：

\[
 \boxed{\begin{aligned}
 \mathrm{Fin}&\equiv^\circ_{\rm LT}\mathrm{Fin}\otimes\mathrm{Fin},
 &\mathrm{Fin}&\not\equiv_{\rm Tuk}\mathrm{Fin}\otimes\mathrm{Fin};\\
 \mathrm{Sum}_h&\equiv_{\rm Tuk}\mathrm{Sum}_w,
 &\mathrm{Sum}_h&\not\le^\circ_{\rm LT}\mathrm{Sum}_w,
 \end{aligned}}
\]

其中 $h(n)=1/(n+1)$，$w(n)=1/\lceil\sqrt{n+1}\rceil$。两个权重都显式确定且为正有理数。

证明中使用 ZF 的经典逻辑、分离、替换和良基递归，但不用 AC、可数选择、DC、超滤子引理或依赖选择公理的基数计数。这就是原文 Discussion 4.10 所明确要求的 ZF 版本，并不声称在更弱的直觉主义集合论中也成立。

## 1. 定义及方向

理想作为偏序 $(\mathcal I,\subseteq)$，其对偶滤子 $(\mathcal I^*,\supseteq)$ 与其序同构，见原文 Lemma 4.3。只需在理想上给出两对见证，然后取对偶滤子。

对有向序 $P,Q$，按原文 Fact 4.2(ii)，$P\le_{\rm Tuk}Q$ 的证据是一张将 $Q$ 的每个共尾子集送到 $P$ 的共尾子集的映射。特别地，若从 $Q$ 到 $P$ 的映射单调且具有共尾像，那么它满足此要求。本稿直接构造这种映射，不依赖 ZF 中需另外检查的不同 Tukey 定义之间的等价。必要时也给出 Fact 4.2(i) 的无界集映射。

按原文 Definitions 3.8、3.9 和 Remark 3.10，$\mathcal I\le^\circ_{\rm LT}\mathcal J$ 意指存在一个固定的部分连续函数 $\Phi:\subseteq\omega^\omega\to\omega$，对每个 $A\in\mathcal I^*$，存在一棵非空、前缀闭合的 $\mathcal J^*$-branching 树 $T_A$，使所有无限枝都属于 $\Phi$ 的定义域且输出属于 $A$。其中包括根在内的每个节点的即时后继索引集都属于 $\mathcal J^*$。对于其他明确可数的基底集，可用固定显式双射与 $\omega$ 互换。

底层连续函数可按原文 Convention 2.5 取一个固定反链 $\Delta\subseteq\omega^{<\omega}$，带数值标号 $a:\Delta\to\omega$：对无限序列 $x$，$\Phi(x)$ 有定义当且仅当 $x$ 延伸某个 $d\in\Delta$，此时其值为 $a(d)$。

## 2. 第一分离：$\mathrm{Fin}$ 与 $\mathrm{Fin}\otimes\mathrm{Fin}$

令 $\mathcal F=\mathrm{Fin}$。在 $\omega^2$ 上令

\[
 \mathcal D=\mathrm{Fin}\otimes\mathrm{Fin}
  =\{B\subseteq\omega^2:\{i:B_i\text{ 无限}\}\text{ 有限}\},
 \quad B_i=\{j:(i,j)\in B\}.
\]

两者都是真正的适当理想，包含所有有限集。

**游戏化等价。** 令两坐标输出函数为 $\Phi(x)=(x(0),x(1))$，或用固定配对函数编码为自然数。给定任何 $A\in\mathcal D^*$，集合 $E=\{i:A_i\text{ 余有限}\}$ 余有限。第一层允许 $i\in E$，第二层允许 $j\in A_i$，其余层允许所有自然数。这棵非空树每个后继索引集都余有限，输出均属于 $A$，所以 $\mathcal D\le^\circ_{\rm LT}\mathcal F$。

反方向取固定双射 $p:\omega^2\to\omega$。每个 $A\in\mathcal F^*$ 的原像 $p^{-1}[A]$ 都是余有限的 $\omega^2$ 子集，尤其属于 $\mathcal D^*$。这给出一次询问的连续输出函数见证 $\mathcal F\le^\circ_{\rm LT}\mathcal D$。

**Tukey 不等价。** $\mathcal F$ 有显式可数共尾序列 $([0,n])_{n<\omega}$。而 $\mathcal D$ 无可数共尾序列：给任意 $B_n\in\mathcal D$，递归选互不相同的行 $i_n$，使 $(B_n)_{i_n}$ 有限；具体取尚未使用且该行有限的最小行号。这可能，因为坏行有限，以前已用的行也有限。再令 $j_n$ 为不属于 $(B_n)_{i_n}$ 的最小自然数。集合 $C=\{(i_n,j_n):n<\omega\}$ 在每行至多有一个点，所以属于 $\mathcal D$，却不包含于任何 $B_n$。

如果 $\mathcal D\le_{\rm Tuk}\mathcal F$（按共尾映射定义），则 $\mathcal F$ 的可数共尾序列的像会是 $\mathcal D$ 的可数共尾序列，矛盾。若改用原文 Fact 4.2(i) 的无界集定义，仍可无选择地否定该比较：假设 $u:\mathcal D\to\mathcal F$ 保持无界。对每个 $n$，集合 $E_n=\{A\in\mathcal D:u(A)\subseteq[0,n]\}$ 必有上界于 $\mathcal D$；于是它的**全部成员的并** $U_n=\bigcup E_n$ 本身属于 $\mathcal D$（它包含于任何上界），无需选择一个上界。$U_n$ 构成可数共尾序列，又矛盾。

故第一对满足 Theorem 4.5(i)。

## 3. 第二分离的两个明确可和理想，及其 Tukey 等价

令

\[
 h(n)=\frac{1}{n+1},\qquad
 w(n)=\frac{1}{\lceil\sqrt{n+1}\rceil},\qquad
 \mathcal H=\{A:\sum_{n\in A}h(n)<\infty\},\qquad
 \mathcal W=\{A:\sum_{n\in A}w(n)<\infty\}.
\]

这里 $\lceil\sqrt{n+1}\rceil$ 仅是满足平方 $\ge n+1$ 的最小正整数，不涉及选择。两个级数总和都无穷（且 $w(n)\ge h(n)$），所以均为适当理想。

**$\mathcal H\le_{\rm Tuk}\mathcal W$。** 取显式注入 $q(n)=(n+1)^2-1$。因 $w(q(n))=h(n)$，映射

\[
 \psi:\mathcal W\to\mathcal H,\qquad
 \psi(B)=q^{-1}[B]
\]

良好且单调。对每个 $A\in\mathcal H$，有 $q[A]\in\mathcal W$ 且 $\psi(q[A])=A$，故具有共尾像。相应的无界集映射为 $A\mapsto q[A]$，因为若这些像有公共上界 $B$，则原集合族有公共上界 $q^{-1}[B]$。

**$\mathcal W\le_{\rm Tuk}\mathcal H$。** 递归定义 $k_0=0$，$k_{n+1}>k_n$ 取满足

\[
 \sum_{k_n\le i<k_{n+1}}h(i)\ge w(n)
\]

的最小自然数。调和级数发散保证存在。记 $I_n=[k_n,k_{n+1})$。由于每块非空，$k_n\ge n$，因而每块最大单项 $h(k_n)\le h(n)\le w(n)$。由端点最小性，

\[
 w(n)\le\sum_{i\in I_n}h(i)\le2w(n).
\]

定义

\[
 \theta:\mathcal H\to\mathcal W,\qquad
 \theta(B)=\{n:I_n\subseteq B\}.
\]

此映射良好，因为 $\sum_{n\in\theta(B)}w(n)\le\sum_{i\in B}h(i)$；它单调，并且对每个 $A\in\mathcal W$，集合 $B=\bigcup_{n\in A}I_n\in\mathcal H$，且 $\theta(B)=A$。其共尾性得证。相应的无界集映射为 $A\mapsto\bigcup_{n\in A}I_n$，同样由公共上界的 $\theta$ 像得到。

因此 $\mathcal H\equiv_{\rm Tuk}\mathcal W$，全程未使用选择公理或一般 Tukey 齐性定理。

## 4. 一个无选择地从任意标签映射提取反例的规则

**引理 1。** 对每个全函数 $g:\omega\to\omega$，可在 ZF 中以一套固定、无参数的规则指定一个 $H_g\in\mathcal H$，使 $g^{-1}[H_g]\notin\mathcal W$。

**证明。** 记

\[
 v_j=\sum_{g(i)=j}w(i)\quad(j\in\omega),
\]

非负计数级数以有限部分和的上确界定义，允许 $\infty$。若某个 $v_j=\infty$，令 $H_g=\{j\}$ 其中 $j$ 取最小者，这已满足要求。以下假设所有 $v_j$ 有限。

对正整数 $C$，记 $E_C=\{j:v_j>C h(j)\}$。若存在 $C$ 同时满足

\[
 \sum_{j\in E_C}h(j)<\infty,\qquad
 \sum_{j\in E_C}v_j=\infty,
\]

取最小这样的 $C$，令 $H_g=E_C$，已得结论。

否则，若某 $C$ 使 $\sum_{j\in E_C}h(j)<\infty$，则必有 $V_C=\sum_{j\in E_C}v_j<\infty$。对任意 $N\ge1$，若 $i<N$ 且 $g(i)=j\notin E_C$，则

\[
 \frac{1}{\lceil\sqrt N\rceil}\le w(i)\le v_j
 \le \frac{C}{j+1},
\]

故 $j+1\le C\lceil\sqrt N\rceil$。于是将前 $N$ 个权重按其映像分为 $E_C$ 内外两部分：

\[
 \begin{aligned}
 \frac{N}{\lceil\sqrt N\rceil}
 &\le\sum_{i<N}w(i)\\
 &\le V_C+\sum_{\substack{j\notin E_C\\j+1\le C\lceil\sqrt N\rceil}}v_j\\
 &\le V_C+C\big(1+\log(C\lceil\sqrt N\rceil)\big).
 \end{aligned}
\]

左边为 $\Omega(\sqrt N)$ 而右边为 $O(\log N)$，矛盾。因此在当前情形，对所有正整数 $C$，$E_C$ 的 $h$ 权重和必定无穷。

于是给每个 $k\ge1$，递归选严格向右、互不相交的有限区间 $[L_k,R_k]$，其中 $L_k$ 取满足 $L_k\ge k^2$ 且超过此前所有区间终点的最小整数（第一步无需第二限制）。令 $R_k$ 为使

\[
 \sum_{j\in E_{k^2}\cap[L_k,R_k]}h(j)\ge k^{-2}
\]

成立的最小整数。因为 $E_{k^2}$ 的任意尾部 $h$ 总和无穷，$R_k$ 存在；因为 $L_k\ge k^2$，每项 $h(j)\le k^{-2}$。故 $H_k=E_{k^2}\cap[L_k,R_k]$ 满足

\[
 k^{-2}\le\sum_{j\in H_k}h(j)\le 2k^{-2},\qquad
 \sum_{j\in H_k}v_j\ge k^2\sum_{j\in H_k}h(j)\ge1.
\]

令 $H_g=\bigcup_{k\ge1}H_k$，其 $h$ 权重和有限，而 $v$ 权重和无穷。非负可数求和重排可以直接由有限部分和上确界验证，不需要选择；从而 $\sum_{i\in g^{-1}[H_g]}w(i)=\sum_{j\in H_g}v_j=\infty$。

给定 $g$，上述三个分支析取由经典 ZF 的排中律保证，并且每个分支都以最小整数、确定性递归和集合运算指定唯一的 $H_g$。故这是 ZF 中真正定义良好的见证规则，而不是仅仅为每个 $g$ 提供非统一存在性论证。证毕。

## 5. 无选择的游戏化非归约

反设固定 $\Phi$ 见证 $\mathcal H\le^\circ_{\rm LT}\mathcal W$，取其固定有限输出反链 $\Delta$ 与标号 $a$。

先对目标 $\omega$ 取一次见证树 $T_0$，剪掉每个 $\Delta$ 中节点的严格后代，得

\[
 S=\{s\in T_0:\nexists d\in\Delta\ (d\subsetneq s)\}.
\]

同原定义，$S$ 非空且前缀闭合，每个非叶的即时后继索引集属于 $\mathcal W^*$，叶恰为 $T_0\cap\Delta$。因所有 $T_0$ 无限枝必须延伸某个输出节点，$S$ 不存在无限枝。它在 ZF 中是良基的：若某个非空节点集合无延伸方向的终结节点，可用固定的自然数编码，每步取该集合内的最小严格延伸节点，得到无限严格前缀链，其并为 $S$ 无限枝，矛盾。

故可以从叶向上良基递归标记 $\nu:S\to\omega\cup\{\bot\}$：叶 $d$ 标记 $a(d)$；非叶 $s$ 若某 $c\in\omega$ 的子节点纤维

\[
 P_{s,c}=\{n:s^\frown n\in S,\ \nu(s^\frown n)=c\}
\]

不在 $\mathcal W$，标记最小这样的 $c$；否则标记 $\bot$。称 $s$ 为 critical，若 $\nu(s)=\bot$ 且它的 $\bot$-后继索引集属于 $\mathcal W$。

这种标号思路源于原作者的 critical-node 分离论证（其后续论文 arXiv:2605.21473v1 Definition 1.18 等）。以下是无选择的完整验证。

对任意 $\mathcal W^*$-branching 树 $T$，相交 $R=S\cap T$ 非空。每个共同的非叶（就 $S$ 而言）节点的 $R$ 后继集是两个 $\mathcal W^*$ 集之交，仍属于滤子，因此 $R$ 不产生新叶，且其叶都是 $S$ 叶。

若 $R$ 中某节点标记 $c\in\omega$，则可从它向下走到同标记的叶：每一步的同标记后继索引集合 $\mathcal W$-正，必与 $R$ 保留的滤子后继集相交，取最小共同索引。若永不终止便产生 $S$ 的无限枝，矛盾。类似地，若 $R$ 根标记为 $\bot$，则 $R$ 必触及 critical 节点；否则可每步取最小的仍标记 $\bot$ 的后继索引，因为在非 critical 的 $\bot$ 节点这个索引集合是正集，且任何叶不标记 $\bot$，同样会产生无限枝。

若根标记为 $c\in\omega$，要求归约给出目标 $\omega\setminus\{c\}$ 的树 $T$，则 $R=S\cap T$ 中有标记 $c$ 的叶。该叶是 $T\cap\Delta$ 节点，可由取最小后继向下延伸为 $T$ 无限枝，输出 $c$，矛盾。

剩余根标记 $\bot$。对每个 critical 节点 $s$，令

\[
 D_s=\{n:s^\frown n\in S,\ \nu(s^\frown n)\in\omega\}.
\]

由 critical 定义及 $S$ 后继条件，$\omega\setminus D_s\in\mathcal W$：其中只有 $S$ 域外索引与 $\bot$ 后继索引。定义全函数

\[
 g_s(n)=\begin{cases}
 \nu(s^\frown n),&n\in D_s,\\
 0,&n\notin D_s .
 \end{cases}
\]

由引理 1 的**固定规则**赋予每个 critical 节点集合 $H_s=H_{g_s}\in\mathcal H$，使 $g_s^{-1}[H_s]\notin\mathcal W$。删去小集合 $\omega\setminus D_s$ 后，该逆像仍正。由于 $\nu(s)=\bot$，每个自然数标号 $c$ 在 $D_s$ 内的逆像都是 $\mathcal W$-小集，有限标号集合也一样。

现在固定 $\omega^{<\omega}$ 的显式自然数编码。若编码 $m$ 对应 critical 节点 $s$，令 $A_m=H_s$；否则令 $A_m=\varnothing$。由前述统一规则和替换公理，$(A_m)_{m<\omega}$ 是 ZF 中定义的序列，**不是**从可数个非空候选集合中任意选取一个元素。

对每个 $m$ 令 $N_m$ 为使 $\sum_{i\in A_m\setminus[0,N_m)}h(i)<2^{-(m+1)}$ 的最小自然数，定义

\[
 H=\bigcup_{m<\omega}(A_m\setminus[0,N_m)).
\]

显然 $\sum_{i\in H}h(i)\le1$，故 $H\in\mathcal H$，且每个 $A_m\setminus H$ 有限。对 critical $s$，因 $H_s\setminus H$ 有限，其标号逆像在 $D_s$ 内属于 $\mathcal W$，故删去它不损正性。因此

\[
 Q_s=\{n\in D_s:g_s(n)\in H\}\notin\mathcal W
 \qquad\text{对所有 critical }s.
\]

让假设的归约针对目标 $\omega\setminus H$ 给出树 $T$，取 $R=S\cap T$。由根标记为 $\bot$，$R$ 触及 critical 节点 $s$。其 $R$ 后继属于滤子 $\mathcal W^*$，与 $Q_s$ 必交。任选最小交点，得到 $R$ 中具有数值标记 $c\in H$ 的孩子。沿同标记下降得到 $R$ 叶 $d$，其输出标号为 $c$；沿 $T$ 最小后继延伸成无限枝，输出 $c\in H$，与目标为 $\omega\setminus H$ 矛盾。

因此 $\mathcal H\not\le^\circ_{\rm LT}\mathcal W$。这与 §3 的 Tukey 等价合起来证明原 Theorem 4.5(ii)。

## 6. 无选择性说明、先案及范围

综上四个理想均为 ZF 中直接定义的具体对象。取对偶滤子即得到原 Theorem 4.5 所需的两对滤子，得出 Problem 4 的完整 ZF 构造性证明。与原文不同，第一对使用最简单 Fubini 平方和共尾性，第二对完全不涉及超滤子的存在。

所有需要从可数对象连续取值的地方都有确定性规则：自然数最小索引、确定性有限区间和首次停止节点、自然数编码、有限部分和上确界以及良基递归。特别地，引理 1 提供每个 critical 函数反例的统一规则，构造整个反例序列只需替换公理。这一细节保证没有隐藏的可数选择。

截至 2026-12-27，已经核查源文最新版 v2 仍保留 Problem 4 与 Discussion 4.10；同作者后续 arXiv:2605.21473v1 聚焦游戏化序的非线性和 Ramsey 类理想，不包含这两对显式 ZF Tukey 分离见证；公开论文检索、WRS 论文与题目索引、本仓库索引及公开 Hexagon/aiXiv 搜索未见同问题解答，Hexagon 站内独立复核 gamified Katetov Tukey、constructive incomparability、Kihara Ng choice、Tukey Katetov、gamified 均无匹配。原作者已有 Fubini 平方等价与 critical-node 思想明确归属，本文增量是两对具体理想及其完整的无选择 Tukey/游戏化分离，不声称基础工具本身的新颖性。
