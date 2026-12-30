# P-理想的游戏化 Katětov 归约坍缩及可和理想与调和权重的精确比较

**问题来源**：Takayuki Kihara 与 Ming Ng, *The Game-Theoretic Katětov Order and Idealised Effective Subtoposes*, [arXiv:2602.08138v2](https://arxiv.org/abs/2602.08138v2)，[§7.1, Problem 6，第49页](https://arxiv.org/pdf/2602.08138v2#page=49)，提出系统研究经典 Katětov 非归约在游戏化版本中是否仍成立。另见同一作者 *The Gamified Katětov Order is not linear (in fact, very much not so)*, [arXiv:2605.21473v1](https://arxiv.org/abs/2605.21473v1)，[Discussion 2.9，第11页](https://arxiv.org/pdf/2605.21473v1#page=11)：其 Construction 2.1 所构造的可和理想与调和可和理想之间的完整比较仍待确定。

**结论**：

**定理 A（P-理想的坍缩）。** 给定任意适当理想 $\mathcal I,\mathcal J$（均为 $\omega$ 上含所有有限集的理想），若 $\mathcal I$ 是 P-理想，则

\[
 \boxed{\mathcal I\le^\circ_{\rm LT}\mathcal J
       \iff\mathcal I\le_K\mathcal J.}
\]

因此所有以 P-理想为左端的经典 Katětov 非归约都保留在游戏化序中，不必逐一重新处理良基 Fubini 迭代。特别地，在全部 P-理想上这两个预序一致。

**定理 B（调和比较）。** 对任意单调不增、处处正、趋于零且总和无穷的权重序列 $w(k)\le 1$，设

\[
 W(k)=\sum_{i\le k}w(i),\qquad L_w(k)=1+\log(1/w(k)).
\]

记 $h(k)=1/(k+1)$，则有精确数值判据

\[
 \boxed{\begin{aligned}
 \mathrm{Sum}_h\le^\circ_{\rm LT}\mathrm{Sum}_w
   &\iff W(k)=O(L_w(k)),\\
 \mathrm{Sum}_w\le^\circ_{\rm LT}\mathrm{Sum}_h
   &\iff L_w(k)=O(W(k)).
 \end{aligned}}
\]

将之代入作者 Construction 2.1，得到每组其允许的区间/权重参数和每个余集无限的 $S$ 的完整比较判据，且调和理想必不与此类 $\mathrm{Sum}_S$ 等价。严格小于、严格大于、不可比三情形都能在原构造允许的参数范围内实现；固定参数时某个中间归约见证存在亦有明确的充要条件 (3)。这直接解决后续 Discussion 2.9 的比较问题；不存在与参数无关的统一比较方向。

本稿同时是已提交的零密度/调和理想 Problem 6 具体解答的独立推广，不把该具体题重复计为一个新答案。

## 1. 原定义与有限代表

$\mathcal I$ 是 P-理想，意指任意序列 $A_n\in\mathcal I$ 有 $A\in\mathcal I$，使所有 $A_n\setminus A$ 有限。对偶滤子记为 $\mathcal I^*=\{\omega\setminus A:A\in\mathcal I\}$。

经典 Katětov 归约为

\[
 \mathcal I\le_K\mathcal J
 \iff (\exists g:\omega\to\omega)(\forall A\in\mathcal I)\ g^{-1}[A]\in\mathcal J.
\]

按原文 Definitions 3.8、3.9、Remark 3.10，游戏化归约 $\mathcal I\le^\circ_{\rm LT}\mathcal J$ 则意指存在固定部分连续函数 $\Phi:\subseteq\omega^\omega\to\omega$，对每个 $A\in\mathcal I^*$ 都有一棵非空的 $\mathcal J^*$-branching 树 $T_A\subseteq\omega^{<\omega}$ 使 $[T_A]\subseteq\operatorname{dom}(\Phi)$ 且 $\Phi[[T_A]]\subseteq A$。Branching 表示包括根在内的每个节点的即时后继索引集都属于 $\mathcal J^*$。

按原文 Convention 2.5，能够用固定反链 $\Delta\subseteq\omega^{<\omega}$ 及函数 $a:\Delta\to\omega$ 表示 $\Phi$。其定义域正是 $\bigcup_{d\in\Delta}[d]$，其中 $[d]=\{x\in\omega^\omega:d\subseteq x\}$，对 $x\in[d]$ 有 $\Phi(x)=a(d)$。

若 $g$ 见证经典归约，则 $\Phi(x)=g(x(0))$ 见证游戏化归约：对 $A\in\mathcal I^*$，令第一层允许 $g^{-1}[A]\in\mathcal J^*$，之后任意。以下证明 P-理想情形的逆向，这是非平凡方向。

## 2. 固定一棵良基的运算树

反设 $\mathcal I\not\le_K\mathcal J$，而固定 $\Phi$ 见证游戏化归约。对 $\omega\in\mathcal I^*$，选其见证树 $T_0$。在首次遇到输出反链 $\Delta$ 时剪掉严格后代：

\[
 S=\{s\in T_0:\nexists d\in\Delta\ (d\subsetneq s)\}.
\]

$S$ 是非空前缀闭合树。其叶精确为 $T_0\cap\Delta$，每个非叶节点的即时后继仍是 $T_0$ 中的整个即时后继集，因此属于 $\mathcal J^*$。任何 $S$ 的无限枝也是 $T_0$ 的枝，却没有输出反链前缀，与 $[T_0]\subseteq\operatorname{dom}(\Phi)$ 矛盾。因此 $S$ 良基。

今后称 $R\subseteq S$ 为合法子树，若它非空、前缀闭合，其叶均为 $S$ 的叶，且所有非叶的即时后继集属于 $\mathcal J^*$。对于任意 $\mathcal J^*$-branching 树 $T$，$S\cap T$ 自动是合法子树：两树都含根；在一个共同的非叶（就 $S$ 而言）节点处两个即时后继集的交仍属于滤子 $\mathcal J^*$，因此该节点不会成为新叶。所有叶必是 $S$ 的叶。

## 3. 良基标记及 critical 节点

在固定 $S$ 上从叶向上作良基递归，定义标记

\[
 \nu:S\to\omega\cup\{\bot\}.
\]

叶 $d$ 的标记为 $a(d)$。对非叶 $s$，令 $J_s=\{n:s^\frown n\in S\}\in\mathcal J^*$。若某个 $c\in\omega$ 的标号纤维

\[
 P_{s,c}=\{n\in J_s:\nu(s^\frown n)=c\}
\]

是 $\mathcal J$-正集（即不在 $\mathcal J$ 中），则令 $\nu(s)$ 为这种 $c$ 中最小的一个；否则令 $\nu(s)=\bot$。这沿良基树定义良好。

称 $s$ 为 critical，若 $\nu(s)=\bot$ 且 $\{n\in J_s:\nu(s^\frown n)=\bot\}\in\mathcal J$。每个 critical 节点一定是非叶。对它的数值标记域

\[
 D_s=\{n\in J_s:\nu(s^\frown n)\in\omega\}
\]

有 $\omega\setminus D_s\in\mathcal J$：域外索引是 $\omega\setminus J_s$ 与 $\bot$-后继索引集之并，均小。又因为 $\nu(s)=\bot$，每个数值标记纤维 $P_{s,c}\in\mathcal J$。

这一标号机制取自原作者的 critical-node 分离思想（2605.21473v1, Definition 1.18 与 Lemmas 1.20–1.21）。这里仅在固定的实际良基树 $S$ 上运用，并重新验证以下所需性质。

**标记下降性质。** 若 $R$ 是合法子树、$s\in R$ 且 $\nu(s)=c\in\omega$，则存在 $R$ 的叶 $d\supseteq s$，满足 $a(d)=c$。

事实上，若 $s$ 尚非叶，$P_{s,c}\notin\mathcal J$；而 $R$ 保留的即时后继索引集属于 $\mathcal J^*$。两者必有交点，否则正集会包含在滤子集合的理想小补集中。选择一个交点对应的孩子，仍标记 $c$。如此下降必在有限步内到达叶，否则产生 $S$ 的无限枝。此时 $a(d)=\nu(d)=c$。

**critical 触及性质。** 若 $R$ 是合法子树且 $\nu(\varnothing)=\bot$，则 $R$ 中有 critical 节点。

若当前 $\bot$ 节点尚非 critical，则其 $\bot$-后继索引集为 $\mathcal J$-正集，必与 $R$ 保留的滤子后继集相交。选择一个交点对应的 $\bot$-孩子，继续。若一直不触及 critical，则产生无限枝；而 $\bot$ 节点又不可能是叶，因为每个叶都具有自然数标号。因此必须触及 critical。

在这两个递归下降中，可以每步取最小可用索引；不需要把树的高度假设为有限，也没有要求所有枝具有统一长度上界。

## 4. P 性消灭多轮归约

若根标号为 $c\in\omega$，令 $H=\{c\}\in\mathcal I$。假设的游戏化归约对 $\omega\setminus H$ 应给出见证树 $T$。然而 $R=S\cap T$ 是合法子树，标记下降性质给出叶 $d\in R$，$a(d)=c$。由于 $d\in T\cap\Delta$，可沿 $T$ 选择后继取得无限枝 $x\supseteq d$。于是 $\Phi(x)=c$，与 $\Phi[[T]]\subseteq\omega\setminus H$ 矛盾。

现设根标号 $\bot$。由 critical 触及性质（对 $R=S$）可知至少有一个 critical；所有 critical 节点构成可数集合。

对每个 critical 节点 $s$，将 $n\mapsto\nu(s^\frown n)$ 的数值域 $D_s$ 上的函数扩展成全函数 $g_s:\omega\to\omega$，例如在 $\omega\setminus D_s$ 上赋值 $0$。由 $\mathcal I\not\le_K\mathcal J$，**每一个**这样的全函数都有反例 $H_s\in\mathcal I$，使 $g_s^{-1}[H_s]\notin\mathcal J$。

由于域外索引集 $\omega\setminus D_s$ 小，删去域外索引后的集合 $g_s^{-1}[H_s]\cap D_s$ 仍是正集；否则其与被删小集之并使原逆像也小。

由 $\mathcal I$ 是 P-理想，选统一 $H\in\mathcal I$，使每个 $H_s\setminus H$ 有限。对 critical $s$，任何有限 $F\subseteq\omega$ 的数值标号逆像 $g_s^{-1}[F]\cap D_s$ 是有限多个 $P_{s,c}$ 之并，属于 $\mathcal J$。特别地，删掉有限输出差 $H_s\setminus H$ 的全部反像不会损失正性。所以

\[
 P_s=\{n\in D_s:\nu(s^\frown n)\in H\}\notin\mathcal J
 \qquad\text{对每个 critical }s.
\]

最后对 $A=\omega\setminus H\in\mathcal I^*$，取游戏化归约所给见证树 $T$。令 $R=S\cap T$，它合法。由 critical 触及性质选 $s\in R$ 为 critical。由于 $P_s$ 为正，且 $R$ 在 $s$ 的后继集属于 $\mathcal J^*$，存在 $n\in P_s$ 使 $s^\frown n\in R$。此孩子的自然数标号 $c$ 属于 $H$。由标记下降性质，$R$ 有叶 $d$ 延伸该孩子且 $a(d)=c$；沿 $T$ 从 $d$ 延伸出一个无限枝 $x$，则 $\Phi(x)=c\in H$，矛盾。

由此 $\mathcal I\not\le_K\mathcal J$ 蕴含 $\mathcal I\not\le^\circ_{\rm LT}\mathcal J$，完成一般坍缩定理。

## 5. 可和理想与调和理想：数值比较

任意可和理想 $\mathrm{Sum}_w=\{A:\sum_{i\in A}w(i)<\infty\}$ 是 P-理想。事实上，给 $A_n\in\mathrm{Sum}_w$，选 $k_n$ 使 $\sum_{i\in A_n\setminus[0,k_n)}w(i)<2^{-n}$；令 $A=\bigcup_n(A_n\setminus[0,k_n))$，则 $\sum_{i\in A}w(i)<\infty$，且 $A_n\setminus A$ 有限。

以下使用 Jialiang He、Zuoheng Li 与 Shuguo Zhang, *Structure of Summable Tall Ideals under Katětov Order*, Journal of Symbolic Logic 90(2) (2025), 725–751（2023 online），[Theorem 4.1 (1)⇔(6)](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/structure-of-summable-tall-ideals-under-katetov-order/32DB22F85BF4EA517AD63A6FC893C6F9)。对于正、有理、非增且趋零、总和无穷的 $f,g$，令 $F(l)=\sum_{i\le l}f(i)$、$G(k)=\sum_{i\le k}g(i)$。其已证判据是

\[
 \mathcal I_f\le_K\mathcal I_g\iff
 \exists M\in\mathbb N_{>0}\ \forall k,l\in\omega:
 \big(G(k)>MF(l)\Longrightarrow g(k)\le Mf(l)\big).
 \tag{*}
\]

本稿的 Construction 2.1 权重和调和权重均满足这些假设。一般实数权重可逐项向下取至最近的二次幂，以非增、正、有理且相差至多因子 2 的权重序列替换，不会改变理想、部分和的大 O 比较或对数权重的大 O 比较。以下可直接限制在有理权重。

令 $h(n)=1/(n+1)$，$H(l)=\sum_{i\le l}h(i)$。积分比较给

\[
 \log(l+2)\le H(l)\le 1+\log(l+1).
 \tag{1}
\]

令 $W(k)=\sum_{i\le k}w(i)$，$L(k)=1+\log(1/w(k))$。假定 $w(0)\le1$，于是 $L(k)\ge1$；权重整体乘正常数不改变理想，并不影响这些大 O 判据。

### 5.1 调和理想在左端

若 $\mathrm{Sum}_h\le_K\mathrm{Sum}_w$，取 (*) 的 $M$。固定 $k$，令 $l=\lceil M/w(k)\rceil$，则 $w(k)>M/(l+1)$，所以由 (*) 的逆否命题 $W(k)\le M H(l)$。由 (1) 及 $w(k)\le1$，

\[
 W(k)\le M\big(1+\log(M/w(k)+2)\big)
       \le M\big(L(k)+\log(M+2)\big).
\]

得 $W=O(L)$。

反之设 $W(k)\le C L(k)$ 对所有 $k$ 成立（有限初段可以扩大 $C$ 吸收）。选整数 $M\ge C$ 且 $\log M\ge1$。若 $w(k)>M h(l)$，则 $l+1>M/w(k)$，故

\[
 H(l)\ge\log(l+2)>\log(M/w(k))\ge L(k).
\]

于是 $W(k)\le C L(k)\le M H(l)$。这正是 (*) 的逆否形式。故等价成立。

### 5.2 调和理想在右端

若 $\mathrm{Sum}_w\le_K\mathrm{Sum}_h$，取 (*) 中相应 $M$。对足够大的 $k$，有 $1/(2M w(k))\ge1$；令 $l+1=\lfloor 1/(2M w(k))\rfloor$。则 $h(l)\ge 2M w(k)>M w(k)$。由逆否形式 $H(l)\le M W(k)$，另一方面

\[
 H(l)\ge\log(l+2)\ge\log(1/(2M w(k)))
       =L(k)-1-\log(2M).
\]

因 $W(k)\ge w(0)>0$，常数项可吸收，有限初段也可吸收，得到 $L=O(W)$。

反之，若 $L(k)\le C W(k)$ 对所有 $k$ 成立，取整数 $M\ge\max(1,C)$。若 $h(l)>M w(k)$，则 $l+1<1/(M w(k))$，故

\[
 H(l)\le1+\log(l+1)\le L(k)\le M W(k).
\]

由 (*) 得到此方向的比较，即 $\mathrm{Sum}_w\le_K\mathrm{Sum}_h$。

结合 §4，对两种比较均可将 $\le_K$ 精确替换为 $\le^\circ_{\rm LT}$。这里只借用既有文献 (*) 的定理，新的内容是把游戏化归约化成该判据并化简为与调和权重的两个显式渐近比较式。

## 6. 原作者 Construction 2.1 的完整比较规则

按 2605.21473v1, Construction 2.1，设 $I_n$ 是连续有限区间分割，$d_n=|I_n|$，$B_n=\sum_{j<n}d_j$；正有理 $r_n$ 递减，$d_0=r_0=1$；对于 $n\ge1$ 有

\[
 B_n\le r_n d_n,\qquad d_n r_{n+1}\le 2^{-n-1}\quad(n\ge0).
\]

给定余集无限的集合 $S\subseteq\omega$，定义块权重

\[
 w_n=\begin{cases}r_n&n\notin S,\\ r_{n+1}&n\in S,\end{cases}
 \qquad
 w(k)=w_n\ (k\in I_n),\qquad M_n=\sum_{j<n}d_j w_j.
\]

这正是作者的 $\mathrm{Sum}_S$ 权重。它非增（因为 $w_n\ge r_{n+1}\ge w_{n+1}$）且趋零，总和因无限多个重块 $n\notin S$ 而发散。令 $a_n=1+\log(1/w_n)$。在块 $I_n$ 中，$L(k)=a_n$ 恒定，而相应的 $W(k)$ 从 $M_n+w_n$ 增至 $M_n+d_n w_n$。因此 §5 给出两方向完全明确的判据：

\[
 \boxed{\begin{aligned}
 \mathrm{Sum}_{1/n}\le^\circ_{\rm LT}\mathrm{Sum}_S
  &\iff \sup_n\frac{M_n+d_n w_n}{a_n}<\infty,\\
 \mathrm{Sum}_S\le^\circ_{\rm LT}\mathrm{Sum}_{1/n}
  &\iff \sup_n\frac{a_n}{M_n+w_n}<\infty .
 \end{aligned}}
 \tag{2}
\]

式 (2) 对原 Construction 2.1 允许的**每组固定参数**成立，无需改变原构造。

**不可能等价。** 若两边都成立，取无限多个重块 $n\notin S$。则对某常数 $C$ 有

\[
 B_n\le d_n r_n
 \le M_n+d_n r_n\le C(M_n+r_n).
\]

但是 $M_n/B_n\to0$：因为块权重趋于零，给任何 $\epsilon>0$，从足够大块号起所有权重小于 $\epsilon$，所以 $M_n\le C_\epsilon+\epsilon B_n$，再除以 $B_n\to\infty$。且 $r_n/B_n\to0$。这与上式矛盾。故两方向不能同时成立。

### 6.1 参数依赖是本质的

作者允许自由选择满足条件的序列和区间。以下统一令 $r_0=d_0=1$，当 $n\ge1$，在已定 $B_n$ 后选 $r_n$，令

\[
 d_n=\lceil B_n/r_n\rceil.
\]

总可以取正有理 $r_n\le\min(r_{n-1}/2,2^{-n}/d_{n-1})$，从而满足原构造全部条件。用三个选择说明 (2) 的两个方向均不能在任意允许参数下普遍成立。

**例 A：调和理想严格更小。** 每步另要求 $\log(1/r_n)\ge 3B_n$。对任意余集无限的 $S$，因 $w_n\le r_n\le1$，

\[
 M_n+d_n w_n\le B_n+B_n+r_n\le 3 B_n\le a_n
 \quad(n\ge1).
\]

由 (2) 第一方向成立，且由不可能等价，$\mathrm{Sum}_{1/n}<^\circ_{\rm LT}\mathrm{Sum}_S$。特别地，若允许按原条件选择具体参数，则 Discussion 2.9 所问存在一项中间可和理想的目标也肯定成立。

**例 B：块可和理想严格更小。** 取 $S=\varnothing$，每步都令 $r_n=2^{-n}/d_{n-1}$。这自动严格递减，因为 $d_{n-1}\ge d_{n-2}$，而 $d_0=1$。对 $n\ge2$，

\[
 \begin{aligned}
 d_{n-1}&=\lceil 2^{n-1}B_{n-1}d_{n-2}\rceil
       \le 2^{n-1}B_{n-1}^2+1,\\
 a_n&=1+n\log2+\log d_{n-1}=O(B_{n-1}).
 \end{aligned}
\]

第二式使用 $B_{n-1}\ge n-1$ 以及 $\log B_{n-1}\le B_{n-1}$。又 $M_n\ge d_{n-1}r_{n-1}\ge B_{n-1}$。因此 (2) 第二方向成立，得到 $\mathrm{Sum}_S<^\circ_{\rm LT}\mathrm{Sum}_{1/n}$。

**例 C：互不可比。** 仍取 $S=\varnothing$。在正偶数 $n$，选 $r_n$ 很小使 $\log(1/r_n)\ge n B_n$；在奇数 $n$，选 $r_n=2^{-n}/d_{n-1}$。这仍符合递减要求，因 $d_{n-1}\ge B_{n-1}/r_{n-1}\ge 1/r_{n-1}$ 对 $n\ge2$ 成立。偶数步有

\[
 \frac{a_n}{M_n+r_n}\ge\frac{nB_n}{B_n+1}\longrightarrow\infty ,
\]

故 (2) 第二方向失败。在奇数步，

\[
 \frac{M_n+d_n r_n}{a_n}\ge
 \frac{B_n}{1+n\log 2+\log d_{n-1}}\longrightarrow\infty.
\]

确实 $d_{n-1}\le B_n$，而 $B_{n+1}=B_n+d_n\ge 2B_n$（因 $r_n\le1$），故 $n/B_n\to0$，$\log B_n/B_n\to0$。由 (2)，第一方向也失败。

因此原构造本身没有与参数无关的唯一比较方向；式 (2) 给出完整判定，并补充三种实现在原约束下均可能的事实。

### 6.2 固定任意一组参数时，中间可和理想是否存在的精确回答

作者 Discussion 2.9 还特别提出是否存在余集无限的 $S$，使 $\mathrm{Sum}_{1/n}\le^\circ_{\rm LT}\mathrm{Sum}_S$。对于已经固定的任意允许参数 $(r_n,d_n)$，置 $b_n=1+\log(1/r_n)$，则

\[
 \boxed{\exists S\subseteq\omega\ (\omega\setminus S\text{ 无限并且 }
 \mathrm{Sum}_{1/n}\le^\circ_{\rm LT}\mathrm{Sum}_S)
 \iff
 \liminf_{n\to\infty}\frac{d_n r_n}{b_n}<\infty.}
 \tag{3}
\]

**必要性。** 若存在此 $S$，对其无限多个重块 $n\notin S$，式 (2) 要求 $(M_n+d_n r_n)/b_n$ 一致有界，因此 $d_n r_n/b_n$ 在这一无限指标集中有界。

**充分性。** 反之，取 $C<\infty$，使 $E=\{n:d_n r_n\le C b_n\}$ 无限。由于 $r_n\to0$，有 $b_n\to\infty$。递归从 $E$ 中选严格递增的 $n_j$，使

\[
 1+\sum_{i<j}d_{n_i}r_{n_i}\le b_{n_j}.
\]

令 $S=\omega\setminus\{n_j:j\in\omega\}$。所有轻块质量总和至多 $\sum_n d_nr_{n+1}\le1$。在第 $j$ 个重块结束时，其累计质量不超过

\[
 1+\sum_{i\le j}d_{n_i}r_{n_i}\le (C+1)b_{n_j}.
\]

对于此重块之后、下一个重块之前的任何轻块，累计质量仍不超过 $1+\sum_{i\le j}d_{n_i}r_{n_i}$（这里已计入全部轻块质量上界），而其对数分母 $a_n=b_{n+1}\ge b_{n_j}$。第一重块之前也只有总质量至多 1 的轻块。故对所有块一致有 $(M_n+d_nw_n)/a_n\le\max(1,C+1)$。由 (2) 第一方向成立。这证明 (3)。

由例 A，存在一组原构造允许的参数使 (3) 肯定成立，甚至每个余集无限的 $S$ 都可用。然而例 B 中

\[
 b_n=1+n\log 2+\log d_{n-1}=o(B_n),
 \qquad
 d_nr_n\ge B_n,
\]

其中 $B_n\ge2^{n-1}$，且 $d_{n-1}\le B_n$。因而 $d_nr_n/b_n\to\infty$。对于例 B 的这一组固定参数，**没有任何**余集无限的 $S$ 给出作者提出的中间归约。因此，若作者的问题理解为对其任意预先固定的允许参数普遍问存在性，答案是否定；若只问能否选择允许参数和某个 $S$，答案是肯定；对每个已固定的参数组，式 (3) 给出精确的充要条件。无论如何，Problem 6 中最终严格比较已由本文的一般定理和前一份直接证明解决，不依赖此中间理想的存在。

## 7. 查重、引用和结论边界

- 原作者已经建立 critical-node 标记及若干特殊可和理想的分离。在此基础上，本文以 P 性的可数伪并性质统一全部 critical 节点反例，将这些方法升级至任意 P-理想左端。未把作者既有标记机制归为新成果。
- 2023 He–Li–Zhang 的经典可和 ideal 判据 (*) 完全归于原作者；本文证明其对游戏化版本亦完全适用，并给出特定调和比较和 Construction 2.1 的数值化判定。
- 不声称解决 Kihara–Ng Problem 6 关于非 P-理想的所有方向，也不声称所有理想上两种预序相同。针对具体零密度问题的先前证明仍有效，只是不重复计数。
- 截至 2026-12-27，本地阅读 2602.08138v2 全文及后续 2605.21473v1；两文未陈述这一 P-理想统一坍缩定理，后者仍明确 Discussion 2.9 的比较问题。公开标题/作者/定理关键词检索，WRS 论文及问题索引与公开 Hexagon/aiXiv 搜索均未见对应的游戏化一般定理或上述调和数值判据。Hexagon 站内独立核查 P-ideal、gamified、Katetov order、P-ideal gamified Katetov、Discussion 2.9、harmonic summable ideal 均为零匹配。不能由检索未见先案断言绝对历史优先权。
