# 稳定核心的非幂等性及构造宇宙集合强迫扩张的精确实现

**原题**：Sy-David Friedman、Victoria Gitman 与 Sandra Müller, *Structural Properties of the Stable Core*, Journal of Symbolic Logic, [DOI 10.1017/jsl.2023.10](https://doi.org/10.1017/jsl.2023.10)，[期刊全文](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/structural-properties-of-the-stable-core/17A9FAE3026C1457C77E679E17B16E4F)，§8, Question 2：稳定核心的稳定核心能否真小于稳定核心？原 arXiv:1910.02265v1 的问题位于[第26页](https://arxiv.org/pdf/1910.02265v1#page=26)。期刊最终排版第916页仍明确列出该问。

同节 Question 3 进一步询问何时可以通过 tame、保持 ZFC 的类强迫使原宇宙等于扩张后的稳定核心。

**结论**：

1. 相对于 ZFC 的一致性，稳定核心的稳定核心可以真小于稳定核心。事实上，对每个有限 $n\ge1$，相容存在一个模型，其稳定核心迭代有 $n$ 步连续严格下降。
2. **任意 $L$ 的集合强迫扩张 $W=L[G]$，都是其某个进一步集合强迫扩张的稳定核心。** 更精确地说，对每个指定的 $m\ge1$，可使 $L[S_m^{W[H]}]=W$。这里的 $H$ 可随 $m$ 改变。
3. 对单测度 canonical inner model $L[\mu]$ 的小强迫或适当闭强迫扩张，原文对应编码定理也推出精确的稳定核心实现（详见 §5）。

第一项完整回答 Question 2；后两项只是 Question 3 的明确充分条件，并不声称给出任意大基数宇宙的完整刻画。这里主要是对原作者现成编码构造的进一步推论，原编码定理完全归于原作者，非声称重新证明其内部复杂强迫计算。

## 1. 记号与原定义

在含全部序数的 ZFC 宇宙 $M$ 中，依原文第 1 节的定义，称 $\alpha$ 为 $m$-good，若 $\alpha$ 是强极限基数且 $H_\alpha^M$ 满足 $\Sigma_m$-collection。设

\[
 S^M=\{(m,\alpha,\beta):
   m\ge1,\ \alpha,\beta\text{ 都是 }M\text{ 中的 }m\text{-good 基数},
   \ H_\alpha^M\prec_{\Sigma_m}H_\beta^M\},
\]

并将 $S_m^M$ 记为它的第 $m$ 层。记稳定核心的底层集合宇宙为 $\mathrm{SC}(M)=L[S^M]$。迭代时在这一底层集合宇宙中按同一纯成员关系定义重新计算稳定性谓词，不能把外部的旧谓词直接作为新谓词。

原文第 1 节明确指出 $L[S^M]\subseteq\mathrm{HOD}^M$。同理，各层 $L[S_m^M]\subseteq L[S^M]$，因为 $S_m^M$ 是外部固定谓词 $S^M$ 的第 $m$ 层、可在带该谓词的结构中构造。

我们使用的正是这篇 Friedman–Gitman–Müller 论文的稳定核心定义。原文脚注 1 说明它是早先 Friedman 2012 定义的简化形式，并没有主张两个定义在所有模型中产生完全相同的内模型；本稿也不作额外等价断言。

## 2. 关键补充：弱齐次集合强迫不给 HOD 增添新的集合

**引理。** 设 $W$ 是 ZFC 传递宇宙（或传递内模型），$\mathbb Q\in W$ 是在 $W$ 中弱齐次的集合强迫，$H\subseteq\mathbb Q$ 是 $W$-generic。则

\[
 \mathrm{HOD}^{W[H]}\subseteq W.
\]

这里不要求 $\mathbb Q$ 在 $W$ 中无参数或序数可定义，只要求它属于 $W$。

**证明。** 弱齐次意味着任给条件 $p,q$，存在 $W$ 中的强迫自同构 $\pi$，使 $\pi(p)$ 与 $q$ 相容。所有规范序数名均被自同构固定。因此对于仅用序数参数的任何公式 $\varphi$，不可能有条件强迫它且另一条件强迫它的否定：否则自同构将产生相容的矛盾条件。所以由 forcing theorem，顶条件决定该句。

令 $A\subseteq\theta$ 在 $W[H]$ 中由公式及有限个序数参数唯一定义。在 $W$ 内使用其自身的集合强迫定义关系、原公式和序数参数，即可通过

\[
 A=\{\xi<\theta:\mathbb 1_{\mathbb Q}\Vdash
       \text{“}\xi\text{ 属于该唯一定义的集合”}\}
\]

构造 $A$。这里唯一存在与实际定义的句子也由齐次性决定。故 $W[H]$ 中每个序数可定义的序数集合均属于 $W$。

对于任意 $x\in\mathrm{HOD}^{W[H]}$，其传递闭包连同 $x$ 本身的元素都是序数可定义的。使用 HOD 的可定义良序，可在扩张中由序数参数定义一个带指定根的良基外延关系：它位于某个序数上，并编码 $\operatorname{tc}(\{x\})$ 及 $x$。例如，取 HOD 良序在该传递闭包上的限制及其序型，再由顺序枚举转移真正的成员关系。该关系和指定根都可编码为一个序数可定义的序数集合。由上一步编码属于 $W$；成员关系的良基性向传递内模型 $W$ 向下绝对，外延性也绝对。$W$ 中进行 Mostowski collapse，按唯一性恢复同一 $x$。故 $x\in W$。证毕。

注意：只有要进一步证明 $\mathrm{HOD}^{W[H]}\subseteq\mathrm{HOD}^W$ 时，通常才需要强迫自身在 $W$ 中序数可定义。此处只要求包含于集合宇宙 $W$，所以原编码强迫依赖 $G$ 不构成问题。

## 3. 精确实现任意 $L$ 的集合强迫扩张

令 $\mathbb P\in L$，且 $G$ 是 $L$-generic，令 $W=L[G]$。固定 $m\ge1$。

原文 **Theorem 3.1** 明确证明存在进一步集合强迫扩张 $W[H]=L[G][H]$，满足

\[
 G\in L[S_m^{W[H]}].
 \tag{1}
\]

我们使用的不只是抽象存在命题，而是原定理证明中的**具体强迫**：

- 用 $L$ 中的固定编码先将 $G$ 识别为某个基数 $\kappa$ 的子集；
- 在 $L$ 中，高于该基数选取长度 $\kappa$ 的编码对序列 $\langle (\beta_\xi,\beta_\xi^*)\mid\xi<\kappa\rangle$，以及相应的 $\delta_\xi$，使编码对属于原 $S_m^L$；
- 在 $W$ 中取全支撑的集合大小乘积

\[
 \mathbb C=\prod_{\xi<\kappa} C_\xi,qquad
 C_\xi=\begin{cases}
 \mathbf 1,&\xi\in G,\\
 \operatorname{Coll}(\delta_\xi^+,\beta_\xi),&\xi\notin G .
 \end{cases}
 \tag{2}
\]

这里的 $\kappa$ 是集合序数，编码对序列在 $L$ 中是集合，所选因子序列在 $W$ 中由 $G$ 和该集合序列构成，故 (2) 是 $W$ 中的集合强迫；并非在 $W$ 外给定的不可集合化的类乘积。$H$ 是 $W$ 中此 $\mathbb C$ 的 generic。作者的分析证明恰好保留或破坏相应编码对的 $S_m$ 成员关系，因而推出 (1)。

核对公开期刊原文 §3 Theorem 3.1 及证明（该节中明确写出 full support product），这就是作者所使用的强迫，而不是替换了原编码方案。

**$\mathbb C$ 在 $W$ 中弱齐次。** 每个非平凡因子都是标准 Lévy collapse。可取它的通常表示，即大小 $<\delta_\xi^+$ 的部分函数；对任意两个条件，利用定义域上的排列把第一个条件的定义域移至与第二个条件的定义域不交处。这样的排列诱导强迫自同构，因此两条件相容。平凡强迫显然齐次。任给 $p,q\in\mathbb C$，在 $W$ 中对每个坐标选一个因子自同构 $\pi_\xi$，使 $\pi_\xi(p_\xi)$ 与 $q_\xi$ 相容。这是一个集合索引的选择，且 $W$ 满足 ZFC。逐坐标自同构的积是全支撑积强迫 $\mathbb C$ 的自同构；在 $W$ 内逐坐标取共同延伸，就得到整体相容。故 $\mathbb C$ 弱齐次，虽不必在 $W$ 中序数可定义。

由 §2 引理，

\[
 L[S_m^{W[H]}]\subseteq L[S^{W[H]}]
 \subseteq\mathrm{HOD}^{W[H]}\subseteq W.
 \tag{3}
\]

另一方面，(1) 表示 $L[S_m^{W[H]}]$ 包含 $G$，且它包含全体可构造集合 $L$ 和全部序数；其内部构造的 $L[G]$ 与外部 $W=L[G]$ 相同（集合谓词的可构造层次在这些传递内模型之间绝对）。因此

\[
 W\subseteq L[S_m^{W[H]}].
 \tag{4}
\]

将 (3) 与 (4) 合并：

\[
 \boxed{L[S_m^{W[H]}]=L[S^{W[H]}]
       =\mathrm{HOD}^{W[H]}=W.}
 \tag{5}
\]

特别地，在这个进一步的集合强迫扩张中，原 $W$ 不只是包含在稳定核心中，而与稳定核心**精确相等**。这也是 Question 3 的一个完整正例类别：每个集合强迫的构造宇宙扩张 $L[G]$ 都可由进一步集合强迫实现。集合强迫作为类强迫的特例是 tame 的；不必在这个类别使用任意复杂的真正类大小编码。

## 4. Question 2：非幂等性及任意有限长度下降

从 $L$ 出发，令 $r$ 为 $L$-generic Cohen 实数，$W_1=L[r]$。

Cohen 强迫弱齐次，由 §2，

\[
 L\subseteq\mathrm{SC}(W_1)\subseteq\mathrm{HOD}^{W_1}\subseteq L.
\]

故 $\mathrm{SC}(W_1)=L$。这也正是原作者 Proposition 2.7 证明中明确使用的事实。因为 $r\notin L$，$W_1$ 真大于其稳定核心。

通过 §3，选择进一步集合强迫扩张 $W_2=W_1[H]$，使 $\mathrm{SC}(W_2)=W_1$。于是

\[
 \boxed{
 \mathrm{SC}(\mathrm{SC}(W_2))=\mathrm{SC}(W_1)
 =L\subsetneq W_1=\mathrm{SC}(W_2).
 }
\]

这完整肯定回答了 Question 2，所需一致性强度仅用相对 ZFC 的普通集合强迫构造。

还可有限次重复：置 $W_0=L$、$W_1=L[r]$，已知 $\mathrm{SC}(W_1)=W_0$；若已构造 $W_k$ 为 $L$ 的集合强迫扩张，并且 $\mathrm{SC}(W_k)=W_{k-1}$，则 §3 提供 $W_{k+1}$ 为 $W_k$ 进一步集合强迫扩张且 $\mathrm{SC}(W_{k+1})=W_k$。两步集合强迫的迭代仍是集合强迫，所以 $W_{k+1}$ 仍是 $L$ 的集合强迫扩张，可继续。

每一步扩张均为真：若 $W_{k+1}=W_k$，其稳定核心既等于 $W_k$ 又等于 $W_{k-1}$，与前一步严格性矛盾。因此对每个有限 $n\ge1$，可得到

\[
 W_n\supsetneq\mathrm{SC}(W_n)\supsetneq
 \mathrm{SC}^2(W_n)\supsetneq\cdots\supsetneq\mathrm{SC}^n(W_n)=L.
\]

并且 $\mathrm{SC}(L)=L$。这里仅断言任意给定的有限严格长度，不把有限次迭代未经证明地延伸为单一模型中可数或真类长的下降链。

## 5. 单测度模型上的附加正例

原文 Theorem 4.7（期刊版 §4）假设 $V=L[\mu]$ 是单测度 canonical inner model，$\kappa$ 是其可测基数，$\mathbb P$ 具有小于 $\kappa$ 的大小或是 $\le\kappa$-闭；给 $V$-generic $G$。该定理的证明正是使用 Theorem 3.1 的编码强迫，在高于 $\kappa$ 处实施，使 $G\in\mathrm{SC}(V[G][H])$，且 $\kappa$ 在扩张中仍可测。

在这一具体编码扩张中，由原文 Theorem 4.2 及 Theorem 4.7 的证明，原 canonical inner model $L[\mu]$ 包含于 $\mathrm{SC}(V[G][H])$。因此该稳定核心同时包含 $L[\mu]$ 和 $G$，从而包含 $V[G]$。由于编码强迫仍是上述标准 collapse 与平凡强迫的全支撑集合积，它在 $V[G]$ 中仍弱齐次。由 §2，引理给出反向包含：

\[
 V[G]\subseteq\mathrm{SC}(V[G][H])
     \subseteq\mathrm{HOD}^{V[G][H]}\subseteq V[G].
\]

于是

\[
 \boxed{\mathrm{SC}(L[\mu][G][H])=L[\mu][G].}
\]

这里严格采用 Theorem 4.7 原假设和具体编码构造，不主张对任意大的或破坏可测性的强迫也获得此结论。Question 3 的正例因而还包含这类保持基础 canonical inner model 可测性的扩张。

## 6. 查重、依赖和范围

- 核对 arXiv:1910.02265v1（2019）、作者公开的[提交版本](https://victoriagitman.github.io/files/StableCoreSubmitted.pdf)、及 JSL 正式全文，均保留 §8 Question 2；正式版进一步明确了 Question 3 的 tame class forcing 表述。原文 Theorem 3.1 的编码强迫在这些版本中均为上述具体的集合全支撑积，Theorem 4.7 也明确调用其构造。
- 原文编码定理已经保证 $G\in L[S_m]$。本文没有重复或声称新证明该繁复定理，只增加了其实际 coding forcing 的弱齐次性与由此获得的 HOD/稳定核心上界，从而把包含关系加强为精确等式，并回答原 Question 2。
- 公开搜索 “stable core of the stable core”、作者姓名、DOI/arXiv 编号与 Question 2，WRS 索引及公开 Hexagon/aiXiv 检索未见这一问已有显式解答；这并非证明绝对优先权。鉴于结论是原定理的短推论，领域专家可能早已知道它。Hexagon 站内独立检查 Friedman Gitman、1910.02265、stable core of the stable core、non-idempotence 均无匹配；stable core 检索的两篇作品分属有限组合及化学动力系统，与本题无关。
- 不宣称稳定核心能够实现任意宇宙。尤其原文指出，稳定核心可容纳的大基数存在真正的限制；上述关于 Question 3 的结论仅是构造宇宙和单测度模型的指定集合强迫扩张的充分条件。

## 7. 保留可测性的进一步推广（独立补充，不重复计数）

[MeasurableFiniteIterations.md](MeasurableFiniteIterations.md) 将单测度模型的精确编码推广到任意保持原正规测度迹的集合强迫扩张，并证明任意给定的有限次严格稳定核下降时每层都保留同一可测基数。对 Q2 不重复计数，对 Q3 仍仅是充分条件。独立数学审计通过。[main ff4f266](https://github.com/Infinilux/xiaoti-kuangzuo/commit/ff4f2660cf48f26f3e311fec293a6da1b388f83b)。
