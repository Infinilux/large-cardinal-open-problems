# Goldberg Question 5.2：秩伯克利之上的弱 Mahlo 基数

**研究状态：未解决。** 本篇只研究 [Measurable cardinals and choiceless axioms, Q5.2](https://arxiv.org/pdf/2106.05916v3#page=26)，不继续之前的秩伯克利不一致性证明。背景仅为 ZF 加一个秩伯克利基数 $\lambda$；下面的额外充分条件均明确标出，尚未从背景推出。

目标是存在正则基数 $\kappa>\lambda$，使 $\operatorname{Reg}\cap\kappa$ 在 $\kappa$ 内平稳。普通正则基数的无界性已由 Goldberg Theorem 2.20 证明，但这不保证任何正则基数以下的正则基数平稳，甚至不保证正则基数有正则的极限点。

## 1. 移动的正则闭包点足以证明 Q5.2

**充分条件 A。** 存在正则 $\kappa>\lambda$ 和一个秩段之间的初等嵌入 $j:V_\beta\to V_{\beta'}$，两域足够高以绝对计算 $\kappa,j(\kappa)$ 及相应子集的正则性、闭无界性，且
$$j(\kappa)>\kappa,\qquad j[\kappa]\subseteq\kappa.$$

证明。令 $S=\operatorname{Reg}\cap\kappa$、$C\subseteq\kappa$ 为任意闭无界集。由第二项与序数嵌入的单调性（$j(\alpha)\ge\alpha$），$j[C]$ 在 $\kappa$ 内共尾。因此 $j(C)$ 的闭性及 $\kappa<j(\kappa)$ 给出 $\kappa\in j(C)$。因 $\kappa$ 真正则且 $j(S)=\operatorname{Reg}\cap j(\kappa)$，又有 $\kappa\in j(S)$。于是 $j(S)\cap j(C)\ne\varnothing$，由初等性得 $S\cap C\ne\varnothing$。任意 $C$ 均如此，结论成立。类似的反射计算见 [Goldberg 2025 讲义 §3](https://math.berkeley.edu/~goldberg/conference/Slides/goldberg.pdf#page=3)。

特别是，若有足够高秩段之间的初等嵌入，其临界点大于 $\lambda$，也可满足条件 A：临界点的正则性由固定较短共尾列的通常论证给出。而 rank Berkeley 的定义恰只保证临界点在 $\lambda$ 以下，故不能直接这样完成证明。

## 2. 为什么第一个移动的高正则基数不能解决问题

考虑临界点 $c<\lambda$ 的高秩自嵌入 $j$，假设给定一个被 $j$ 固定的高界 $\gamma>\lambda$，且该域容纳 $\gamma$ 之后至少 $j(c)+1$ 个正则基数及有关序型。令 $r(i)$ 为 $\gamma$ 之后第 $i$ 个正则基数，索引从 0 起编号。由元素性 $j(r(i))=r(j(i))$，所以所有 $i<c$ 的 $r(i)$ 固定，而 $\delta=r(c)$ 是 $\gamma$ 之后第一个被移动的正则基数。

令 $\tau=\sup_{i<c}r(i)$。序列严格递增、$c$ 是无限正则临界点，所以 $\operatorname{cf}(\tau)=c$。且 $\tau>\gamma>\lambda>c$，故 $\tau$ 是奇异序数，不是正则基数。于是 $\tau<\delta$，并且 $\delta$ 以下所有高于 $\gamma$ 的正则基数均不超过 $\tau$。因此 $\delta$ 甚至不是正则基数的极限：它不可能是弱 Mahlo。

由第 1 节，由此类最初移动正则基数导出的 $j[\delta]\subseteq\delta$ 也必然失败。这个精确障碍说明不能单纯利用正则基数无界，再取第一个被移动的正则基数就宣称构造了条件 A；真正的构造需要跨越这种奇异缺口。

## 3. 备选充分条件：正规超滤子上的小候选共尾列

**额外前提。** 设某个正则 $\kappa>\lambda$ 存在非主、$\kappa$-完备正规超滤子 $U$（正规明确指：对任意 $A\in U$ 及压低函数 $f:A\to\kappa$，存在 $U$-大的常值子集）。正规性蕴含每个闭无界子集都属于 $U$：若 $C$ 不属于 $U$，在 $C$ 之外的尾部使用压低函数 $\alpha\mapsto\sup(C\cap\alpha)<\alpha$，正规性使该上确界常值，与 $U$ 的一致性矛盾。

若 $\operatorname{Reg}\cap\kappa\in U$，立即得到所需弱 Mahlo 性。否则可在 $U$-大集上将 $\alpha\mapsto\operatorname{cf}(\alpha)$ 视为压低函数（舍去有限小点），正规性得到一个固定的无限正则 $\rho<\kappa$，使
$$A=\{\alpha<\kappa:\operatorname{cf}(\alpha)=\rho<\alpha\}\in U.$$

如果对一个 $U$-大子集 $A'\subseteq A$，存在一次统一指定的共尾函数族 $s_\alpha:\rho\to\alpha$，则出现矛盾：固定每个 $i<\rho$，$s_\alpha(i)<\alpha$，正规性使其在 $U$-大子集上等于某个常值 $\xi_i$。这个常值由超滤子唯一确定，不必逐项选择见证；由 $\kappa$-完备性对 $\rho$ 项取交，在一个 $U$-大集上整条共尾列相同。于是所有其中的 $\alpha=\sup_{i<\rho}\xi_i$ 相同，违非主性。

更弱的充分条件是能够统一给出非空候选族 $B_\alpha\subseteq{}^\rho\alpha$，其中每条函数共尾于 $\alpha$，且没有从 $B_\alpha$ 到 $\rho$ 的满射。无需选一条候选：对每个 $i<\rho$ 令
$$s_\alpha(i)=\sup\{s(i):s\in B_\alpha\}.$$
若某坐标值域在 $\alpha$ 中共尾，其递增序型至少为 $\rho$，因而可满射到 $\rho$，组合求值得到禁止的满射。故每个 $s_\alpha(i)<\alpha$，且任何一个真实候选的共尾性使新函数也共尾。于是上一段的矛盾仍成立。

**充分条件 B。** 有这样的正规 $\kappa$-完备非主超滤子，并且如果它集中于某个奇异共尾数层，能在大集上统一给出上述不能满射到 $\rho$ 的候选族，则必有 $\operatorname{Reg}\cap\kappa\in U$，故 Q5.2 成立。

这里绝不把任意可测基数都当作满足这个条件。ZF 中可测基数可以是后继基数，后继基数不能是弱 Mahlo。Goldberg Theorem 3.13 的高处可测性不独立解决问题。Theorem 2.24 的良序收集引理可提供候选命中集，但其 Scott 大小界尚未证明足够小到不能满射至这个事后由正规性取得的 $\rho$。还需独立取得所需的正规性及小候选控制，不能偷偷使用选择公理。

## 下一步

A 路线的精确目标是构造一个在 $\lambda$ 以上被移动的正则闭包点，而不是寻找普通正则基数；B 路线则需从已知超滤子构造中获得足够强的正规性和统一小候选共尾列。两种充分条件均为严格的条件推导，尚未给出无条件的肯定或否定答案。


## 4. B 路线的正规性前提可由已知结果取得

前节把正规性与小候选控制均列为额外条件；其实前一项能够从秩伯克利假设取得。以下不假定高可测基数当即带有正规测度，而先核验所需的良基性，再正规化。

固定一个真实 almost-supercompact 基数 $\eta>\lambda$（由 [Goldberg Corollary 2.5、Lemma 2.6](https://arxiv.org/pdf/2106.05916v3#page=6) 取得）。对 $a<\eta$，有真实的 $\theta(V_a)<\eta$：在正确计算 $\theta(V_a)$ 的高秩段使用 almost-supercompact 小嵌入固定 $a$，把该唯一序数的存在反射到低于 $\eta$ 的秩段。尤其任意 Scott 秩低于 $\eta$ 的集合 $X$ 满足 $\aleph(\mathcal P(X))<\eta$。理由是 $X$ 与某个较低秩集合等势，其幂集亦能由某个低于 $\eta$ 的秩段满射；若有很长的单射进该幂集，其逆像给该秩段的序数满射，故 Hartogs 数至多那个秩段的 Lindenbaum 数。

由 Goldberg Theorem 3.13，存在任意高的 $\kappa>\eta$，具有一个非主 $\kappa$-完备超滤子 $U$ on $\kappa$。这里 $\kappa$ 正则：若有小于 $\kappa$ 长的共尾序列，按有界初段分割并利用 $\kappa$-完备性及非主性便矛盾。

对 $Y=\mathcal P(\kappa)$，使用 Goldberg Proposition 2.14(1) 的标准导出正常细超滤子构造，在选择目标高度为 $\Sigma_1$ 正确秩段时，Lemma 3.7 保证所得 $W$ 良基。它集中于 Scott 秩低于 $\eta$ 的 $\sigma\subseteq\mathcal P(\kappa)$，因此 $\aleph(\mathcal P(\sigma))<\eta<\kappa$。这里仅需要 $W$ 良基及最基本的完备性。由 Goldberg Lemma 3.6（取 $\epsilon=\kappa$ 并以现有 $U$ 作滤子），存在扩张 $U$ 的良基超滤子。因为 $U$ 已是超滤子，扩张必等于 $U$。故这个 $U$ 的序数值函数商是良基的，而不诉诸 ZF 中不自动成立的“可数完备即良基”。

现在在 $\kappa^\kappa/U$ 的良序中，取最小的无界函数等价类 $[f]_U$，即对每个 $\xi<\kappa$ 有 $\{\alpha:f(\alpha)>\xi\}\in U$。此类存在（恒等函数即可），选择一个代表并令 $U'=f_*U$。$U'$ 非主且 $\kappa$-完备。

对任意 $U'$-大集上的压低函数 $g$，将其在补集上补默认值。则 $[g\circ f]_U<[f]_U$，按最小性 $g\circ f$ 在 $U$ 意义下有界于某个 $\xi<\kappa$。再由 $\kappa$-完备性，对这一有界值域的各个纤维分割，必有一个常值纤维属于 $U$。所以 $g$ 在 $U'$ 大集上常值，恰为第 3 节要求的正规性。

结论：背景假设确实给出任意高的正规、$\kappa$-完备、非主超滤子。现在 B 路线可以把“取得正规测度”移出待证列表，集中在如何为某一这样的测度的奇异共尾数层取得统一的小候选族。但正常测度可以位于后继基数（此时必集中于非正规基数），故这个剩余条件仍是本质的，不能直接由正规化推出 Q5.2。


## 5. 正规测度下的低参数 HOD 覆盖归约

正规性还给出另一种可核验的选择缺口，不要求候选集的大小直接低于共尾数 $\rho$。

对集合参数 $x$，用 $\mathrm{HOD}_x$ 表示遗传序数可定义（允许固定额外参数 $x$）的内模型。这里只用其规范可良序化性质，以及对于给定 $\alpha$，若 $\mathrm{HOD}_x$ 中存在一条到 $\alpha$ 的短共尾函数，则可在该内模型的规范序数可定义次序下统一选一条。整个定义在全宇宙的 ZF 中使用集合参数 $x$，不要求 $x$ 本身属于 $\mathrm{HOD}_x$。

设 $U$ 为第 4 节取得的 $\kappa$-完备正规非主超滤子。不妨舍去有界初段。对每一个固定 $x$，定义
$$A_x=\{\alpha<\kappa:\operatorname{cf}^{\mathrm{HOD}_x}(\alpha)=\alpha\}.$$
那么 $A_x\in U$。否则，对 $U$-大的 $E=\kappa\setminus A_x$，$\alpha\mapsto\operatorname{cf}^{\mathrm{HOD}_x}(\alpha)$ 是压低函数，正规性使它在某个大子集上常值为 $\rho<\kappa$。在这个子集上，由 $\mathrm{HOD}_x$ 的规范定义顺序，统一取每个 $\alpha$ 在该内模型里长度为 $\rho$ 的共尾列。这些列是真实共尾列。于是第 3 节逐坐标按正规性压低、以 $\kappa$-完备性取交的论证，即得 $U$ 集中于一个点的矛盾。

事实上可同时量化一个有界秩参数层。固定 $a$ 及足够高的上述 $\kappa$ 使 $\aleph(\mathcal P(V_a))<\kappa$，由 Goldberg [Lemma 3.5](https://arxiv.org/pdf/2106.05916v3#page=13)（或者直接按下面的模式分组），$U$ 对 $V_a$ 索引的交封闭。因此
$$
\boxed{\{\alpha<\kappa:\ \forall x\in V_a,\ 
\operatorname{cf}^{\mathrm{HOD}_x}(\alpha)=\alpha\}\in U.}
$$
直接核查交封闭性：若所有 $A_x\in U$ 而其交非大，按每个 $\alpha$ 的失败参数集合 $D_\alpha=\{x\in V_a:\alpha\notin A_x\}$ 分组。这些不同模式是可良序化的 $\mathcal P(V_a)$ 子集（以首次出现位置编序），个数小于 $\kappa$。由 $\kappa$ 完备性，某个失败模式在 $U$-大集上常值。选其任一失败参数 $x$ 便与 $A_x\in U$ 矛盾。

特别地，若 $U$ 不集中于真实正则基数，则对任意事先固定的 $a$（选足够高的 $\kappa$），存在 $U$-大量的真实奇异序数 $\alpha$，但它们在每个 $\mathrm{HOD}_x$（$x\in V_a$）内都正则。每个这样 $\alpha$ 的真实短共尾列必不在任何这些低参数内模型中。

由此给出与第 3 节小候选路线不同的精确充分条件 C：对于某个上述正规 $U$、有界参数层 $V_a$ 且 $\aleph(\mathcal P(V_a))<\kappa$，若每个 $U$-大的真实奇异序数层中，都有 $U$-多的 $\alpha$ 具有某个 $x\in V_a$ 使 $\mathrm{HOD}_x$ 包含它的真实短共尾列，则真实奇异层不可能属于 $U$，从而 $\kappa$ 弱 Mahlo。这里没有为各个 $\alpha$ 选择参数，所有参数已经同时量化。

仍缺少这种统一有界秩参数的覆盖原则。仅说每条共尾列可作为其自身的一个集合参数并无用：其秩可随 $\alpha$ 无界增长，不能应用 $V_a$-闭性。高后继基数正规测度的存在恰表明一般的这种覆盖原则不可能处处成立。


## 6. 已成立的肯定版本：每个 HOD 参数内模型都有任意高的 Mahlo 基数

这是原问题的一个严格内模型版本，而非关于 $V$ 的 Q5.2。

取第 4 节任一高正规、$\kappa$-完备、非主超滤子 $U$。在全宇宙中，对于每个序数 $\xi<\kappa$，不存在从 $\kappa$ 到 $\mathcal P(\xi)$ 的单射：否则用 $U$ 对每个位置 $i<\xi$ 的成员资格取唯一多数值；由 $\kappa$-完备性同时固定全部 $\xi$ 个位置，在一个大集上原单射恒值，违非主性。故在任何 $\mathrm{HOD}_x$（该内模型满足选择公理）中，$2^\xi<\kappa$；并且 $V$ 中 $\kappa$ 正则推出在该内模型中 $\kappa$ 正则。因此 $\kappa$ 在 $\mathrm{HOD}_x$ 中为强不可达基数。

该内模型中 $\kappa$ 以下的强极限基数组成闭无界集，这是其强不可达性给出的标准递增幂集基数迭代结论。一个在该内模型中的闭无界序数集，在 $V$ 中也是真的闭无界（均只量化同样的序数）。由第 5 节，$U$ 集中于 $\mathrm{HOD}_x$ 中正则的序数；与上述闭无界集相交，得
$$
\{\alpha<\kappa:\mathrm{HOD}_x\models\text{“}\alpha
\text{ 是强不可达基数”}\}\in U.
$$
所以这些 $\mathrm{HOD}_x$-不可达基数，甚至与全宇宙 $V$ 的每一个闭无界子集相交。因此
$$
\boxed{\ \mathrm{HOD}_x\models\text{“}\kappa\text{ 为 Mahlo 基数”}\quad
\text{对任意集合参数 }x.\ }
$$
高正规测度存在于任意高处，所以所有这些内模型都具有真无界的 Mahlo 基数类。这里没有假定 $U$ 本身属于内模型。如果 $\aleph(\mathcal P(V_a))<\kappa$，第 5 节的同一交封闭性还说明 $U$-几乎每个 $\alpha$ 同时在所有参数 $x\in V_a$ 的这些内模型中强不可达。

### 进一步：在内模型中的任意小于 $\kappa$ 的迭代 Mahlo 层都成立

固定 $M=\mathrm{HOD}_x$。取一个属于 $M$ 的 $S\subseteq\kappa$ 且 $S\in U$。下证 $M$ 中 $S$ 的平稳反射点，在 $U$ 中组成大集。若反射失败的 $\alpha$ 有 $U$-大集 $A$，可在每个此类 $\alpha$ 的 $M$ 中规范取一闭无界子集 $C_\alpha\subseteq\alpha$，使 $C_\alpha\cap S=\varnothing$；只考虑无限极限 $\alpha$（$U$ 含闭无界集）。这些闭无界见证对 $V$ 中序数仍绝对，不需要在 $V$ 中一般的选择公理。

对每个 $\zeta<\kappa$，在 $\alpha\in A$ 且 $\alpha>\zeta+1$ 上令 $g_\zeta(\alpha)=\min(C_\alpha\setminus(\zeta+1))$。这是压低函数，$U$-几乎处处常值 $\xi_\zeta$，且 $\xi_\zeta>\zeta$。常值由 $U$ 唯一定义，因而可组成整个序列，无需选择。令 $D\subseteq\kappa$ 为序列 $\zeta\mapsto\xi_\zeta$ 的闭包点，其中限制为无限极限序数；$D$ 是真实闭无界。可选 $\gamma\in D\cap S$，因为 $D,S\in U$。对 $\zeta<\gamma$ 的 $\gamma$-多项常值条件取交（$\gamma<\kappa$），再交 $A$ 及 $\gamma$ 之后的尾集，得到一个大集，其中每个 $\alpha$ 的 $C_\alpha$ 在 $\gamma$ 下有共尾多点 $\xi_\zeta<\gamma$。由闭性 $\gamma\in C_\alpha$，与 $\gamma\in S$ 矛盾。

对 $M$ 内 Mahlo 迭代定义，初始层 $S_0$ 为强不可达基数；后继层 $S_{\xi+1}$ 为 $M$ 中属于 $S_\xi$ 且 $S_\xi$ 在其下平稳反射的基数；极限层取交。已经证出 $S_0\cap\kappa\in U$。上段反射引理及 $\kappa$-完备性在每个后继及每个 $<\kappa$ 的极限层保证 $S_\xi\cap\kappa\in U$（规范定义的序列，非逐层选择）。因此 $\kappa$ 在 $M$ 内满足每个小于 $\kappa$ 的如此定义的迭代 Mahlo 层。注意，这个结果依旧不说这些层的基数是 $V$ 中的正则基数。

**原问题所缺的桥梁。** 需要从某个这样强不可达/迭代 Mahlo 的内模型集合中找到全宇宙 $V$ 的正则点（并证明在 $V$ 的所有闭无界集上都能找到）。第 5 节正是在衡量这个共尾性差异；没有一般的覆盖正确性结论将上述内模型证明直接转为 Q5.2。


## 7. 转回 $V$ 的一个明确阻碍：高处弱覆盖本身会失败

这里的弱覆盖指内模型正确计算真实奇异基数的后继；不假定 HOD 猜想的其他等价表述。

由 Goldberg Theorem 3.13，可取任意高的**奇异** almost-supercompact 基数 $\mu$，使其真实后继 $\kappa=\mu^+$ 可测：该定理对合适的闭无界类给出基数或其后继可测，而 $\mu$ 奇异不能是可测基数。取 $\mu$ 超过第 4 节固定的 $\eta$，故上节证明应用于 $\kappa$。

对任意集合参数 $x$，$\mu$ 是真实基数，所以在 $\mathrm{HOD}_x$ 中也是基数。$\kappa$ 在 $\mathrm{HOD}_x$ 中却是强不可达、甚至 Mahlo 基数（第 6 节），所以它在该内模型中不是任何更小基数的后继。由 $\mu<\kappa$ 得
$$
\boxed{(\mu^+)^{\mathrm{HOD}_x}<(\mu^+)^V
=\kappa.}
$$
该不等式对所有 $x$ 同时成立，且这样的真实奇异 $\mu$ 无界（事实上可按定理选其共尾数）。这不是 Q5.2 的否定，但排除了一种可能过于乐观的转移手段：不能在秩伯克利假设下直接要求 HOD（或固定任意集合参数的 HOD）最终正确计算所有真实奇异基数的后继。上述反例恰来自高后继可测基数，而后继在 $V$ 里必不弱 Mahlo。

## 8. 把有界参数覆盖进一步弱化到逐点低于自身秩

一般地，设第 4 节的正规测度 $U$ 位于一个满足 $\forall a<\kappa,\;\aleph(\mathcal P(V_a))<\kappa$ 的正则 $\kappa$（例如 $\kappa$ 具有明确的真闭性：每个 $a<\kappa$ 的 $\theta(V_a)<\kappa$）。这是额外条件，尚未由秩伯克利推出存在此类正规测度。

则不只对每个事先固定的 $a$ 有第 5 节的结论，而且
$$
\{\alpha<\kappa:\ \forall x\in V_\alpha,\ 
\operatorname{cf}^{\mathrm{HOD}_x}(\alpha)=\alpha\}\in U.
$$
证明：若失败点属于 $U$，先舍去非极限点，定义其最小失败参数秩层 $a_\alpha<\alpha$（存在失败参数 $x\in V_{a_\alpha}$）。这个最小层统一定义，不选取失败参数。利用正规性得到一个常值层 $a$，从而违背第 5 节对 $V_a$ 的同时正确性结论。

于是，在这样的测度上若集中的是真实奇异 $\alpha$，这些 $\alpha$ 的短共尾列竟不能在任何由其自身秩以下的参数构成的单参数 HOD 内模型中找到。反过来，若某个这样的测度的 $U$-大真实奇异层中有 $U$-多的 $\alpha$ 的短共尾列出现在某个 $x\in V_\alpha$ 的 $\mathrm{HOD}_x$ 内，就足以完成 Q5.2。条件从“统一固定一个参数秩界”放宽成“每个点各自有一个低于它的参数秩界”。

对于 $\kappa=\mu^+$ 而 $\mu$ 真闭的通常可测后继情形，也可利用 $\mu<\kappa$ 的完备性交合每个 $a<\mu$ 的第 5 节结论，得到对整个 $V_\mu$ 内所有参数的同时结论，而无需假设 $\aleph(\mathcal P(V_\mu))<\kappa$。

综上，本轮未取得一个无条件的 $V$ 中弱 Mahlo 基数：证明了内模型版本、精确的低参数覆盖归约，也找到了全局后继弱覆盖不可作为现成桥梁的真正限制。第 1 节和第 3 节的原始剩余条件，仍需从秩伯克利假设独立推出或找到保持该假设的反例模型。


## 9. 联系已形式化的 Q5.1：高处可数样本原子覆盖相应的序数测度

本节使用用户仓库 [Q5.1 的公开证明与统一 Scott 界](https://github.com/Infinilux/goldberg-q5-1/tree/988b4c1350d4914679aff3990f533614d44fd081)（尤其 README 中的 eventual_of_rankBerkeley 与 quotient_common_theta，以及[纸面证明稿第 1–2 节](https://github.com/Infinilux/goldberg-q5-1/blob/988b4c1350d4914679aff3990f533614d44fd081/goldberg-q5-1.md)）。这里并非从原子性直接猜测选择函数，而是从这两个已给出的结果严格推出一个连接定理。

令 $X_\delta=[\delta]^\omega$，$F_\delta$ 为可数样本 $\omega$-club 滤子，$I_\delta$ 为其对偶理想，$Q_\delta=\mathcal P(X_\delta)/I_\delta$。统一 Scott 界给出一个独立于所有充分高正则 $\delta$ 的 $\theta$，使 $Q_\delta$ 可由 $V_\theta$ 的子集满射；Q5.1 原子性给出每个非零商类有下方原子。对每个原子 $b$ 定义 $W_b=\{A\subseteq X_\delta:b\le[A]\}$。这是规范超滤子，延拓 $F_\delta$，无须逐个选择原子的实际代表。用 $\sup$ 投影至 $\delta$，记 $U_b=\sup_*W_b$。

固定一个足够高的 almost extendible 基数 $\eta$。当 $\delta$ 正则且大于 $\eta$ 时，$F_\delta$ 为 $\eta$-完备。证明：给定长度 $\beta<\eta$ 的一列 $F_\delta$ 大集合，对每一项取**所有**使 $[C]^\omega$ 包含于该项的 $\omega$-club 的非空集合。Goldberg Proposition 2.23 的良序收集引理提供一个 Scott 秩小于 $\eta$ 的命中族。保留其中所有有效 club，而非为各项逐个选一个 club。由 $\eta$ 的真闭性及 $\delta$ 正则，任给 $\xi<\delta$，这些 club 的超过 $\xi$ 的最小点共同有界于 $\delta$；对任一起点迭代取这样的上界 $\omega$ 次，所得上确界属于全部 club。因此交仍为 $\omega$-club。这给出所需完备性。每个原子超滤子 $W_b=F_\delta\restriction B$（$B$ 为 $b$ 的任一代表）也 $\eta$-完备：对其大集合 $A_i$，把它们换成 $A_i\cup(X_\delta\setminus B)\in F_\delta$ 即可取交。$U_b$ 是相应的 $\eta$-完备超滤子，并延拓 $\delta$ 的普通 club 滤子；它集中在共尾数 $\omega$ 的点，因为 $S^\delta_\omega$ 自身是 $\omega$-club，而无限可数样本在其中的上确界仍有共尾数 $\omega$。

将 $\eta$ 取得还高于一个用于 Goldberg Lemma 3.6 的真正 almost-supercompact 基数。由第 4 节的良基性构造，所有 $\eta$-完备的序数超滤子形成一个可良序集合。故
$$\mathcal U_\delta=\{U_b:b\in\operatorname{At}(Q_\delta)\}$$
是可良序集合；由统一 Scott 界，其基数严格小于 $\nu=\theta(V_\theta)$（这里 $\nu$ 是固定序数，与 $\delta$ 无关）。这允许下一步仅使用良序收集，而不是选择一个非良序索引的大族。

**连接定理。** 对每个足够高的正则 $\delta$，任何 $\delta$-完备、包含普通 club、且集中于共尾数 $\omega$ 的超滤子 $U$，都等于某个 $U_b$。

首先，对任何 $A\in U$，以及任意 $\omega$-club $C\subseteq\delta$，可选
$$\alpha\in A\cap S^\delta_\omega\cap\operatorname{acc}(C),$$
因为 $\operatorname{acc}(C)$ 是普通 club。一次选择 $\alpha$ 的共尾 $\omega$ 列，再按最小点在 $C\cap\alpha$ 取共尾样本 $x$，使 $\sup x=\alpha$。故 $\sup^{-1}(A)$ 是 $F_\delta$ 正集，因原子性存在某个 $U_b$ 包含 $A$。

反设 $U$ 与每个 $U_b$ 都不同。以基数小于 $\nu$ 的某个良序枚举 $\mathcal U_\delta$，对每项 $U_i$ 考察全部分隔集合 $S_i=U\setminus U_i$，它们非空。由 Goldberg Theorem 2.24（统一收集界取决于固定 $\nu$，不足长度补默认集合），得到一个 Scott 大小有固定界的命中族 $\tau$；滤去不属于 $U$ 的元素。设统一 Scott 界对应某个固定秩 $r$。事先要求 $\delta$ 足够高，使 $\aleph(\mathcal P(V_r))<\delta$，那么由 Goldberg Lemma 3.5，$\delta$-完备的 $U$ 对 $\tau$ 指标取交封闭（$\tau$ 可由 $V_r$ 的子集覆盖；补默认值即可）。因此 $A_*=\bigcap\tau\in U$。但对每个 $U_i$，$\tau$ 都含一个不在 $U_i$ 的集合，所以 $A_*\notin U_i$。这与第一段矛盾。故 $U=U_b$ 对某个原子成立。

特别地，若 $\eta$ 改取可数共尾的足够高 almost extendible 基数 $\mu$，令 $\delta=\mu^+$，则 Goldberg Theorem 3.13 的相应可测后继与第 4 节保证 $\delta$ 正则（也可直接用 2.18）。上面的 $\mu$-完备性可分成其可数多个有界初段，推出 $\mu^+$-完备性。因此任一 $W_b$ 及 $U_b$ 都是 $\delta$-完备超滤子，后者必集中在共尾数 $\omega$。这样的 $\mu$ 可以从无界闭类中取得任意高。这里不主张正规化后的 $U_b$ 必保留共尾数 $\omega$ 的集中性。

**对 Q5.2 的含义。** 若某个足够高的正规测度集中于 $S^\delta_\omega$，上述定理保证它具有真实可数样本原子上的提升。样本本身给出共尾 $\omega$ 列，却尚不能从样本原子中得到一个只依赖其上确界的共尾列选择函数；第 3 节的矛盾恰说明在正规的投影下不存在这样的选择。尚需一个新的选择、反射或正则性提升定理。不能将测度提升偷换成所需的纤维选择，也不能把共尾数大于 $\omega$ 的正规测度套入本定理。


### 提升可以固定样本序型 $\omega$，但序数因子映射不能直接升格成真实高秩初等嵌入

令 $Y_\delta=\{x\in X_\delta:\operatorname{ot}(x)=\omega\}$。上述连接定理可以只取满足 $b\le [Y_\delta]$ 的原子：其证明的相容性部分，对每个 $A\in U$ 与每个 $\omega$-club $C$，取 $\alpha\in A\cap S^\delta_\omega\cap\operatorname{acc}(C)$ 后，选择的样本可以是严格递增的 $\omega$ 序列在 $C\cap\alpha$ 内的值域，因此既有 $\sup x=\alpha$，又有序型 $\omega$。所以 $\sup^{-1}(A)\cap Y_\delta$ 为正集，取其下方原子即可。其余小序数测度族的分隔证明不变。故提升的 $W=W_b$ 可以满足 $Y_\delta\in W$，而 $U=\sup_*W$。

再说明真实序数良基性。Q5.1 纸面证明第 4 节对每个正集 $A$（此处取任一原子代表）构造 $\pi(\bar D)$ 这样的超滤子，其延拓 $F_\delta$ 且包含 $A$，故正好等于该原子超滤子 $W_b$。该步中高的目标秩段可选择为 $\Sigma_1$ 正确秩段，而不破坏向下反射构造。由 Goldberg Lemma 3.7，源导出超滤子 $\bar D$ 的像 $\pi(\bar D)$ 良基。因此本文涉及的原子 $W_b$ 有良基序数商；这里只使用纸面第 4 节的原子构造，不需要第 5 节未列入最终形式化端点的同时代表分割加强结论。

若进一步 $\delta=\mu^+$、$\mu$ 是共尾数 $\omega$ 的足够高 almost extendible 基数，则上面证明 $W$ 为 $\delta$-完备。假设投影 $U$ 恰为正规、$\delta$-完备超滤子且集中于 $S^\delta_\omega$。在良基序数商中，以恒等函数表示的 $[\mathrm{id}]_U$ 的序型是 $\delta$，理由是其下方每个函数模 $U$ 都可视为压低函数，正规性将其变成常值，而每个 $\xi<\delta$ 的常值确实在恒等函数下。映射
$$k:[f]_U\longmapsto[f\circ\sup]_W$$
对序数值函数给出保序的因子嵌入（可逐个在足够大序数值域的良序商中识别，而不假定整个集合宇宙的超幂是初等的）。由两个超滤子的 $\delta$-完备性，所有序数 $\xi<\delta$ 由常值函数表示，$k$ 固定它们，且 $k(\delta)=[\sup]_W$。

对于 $x\in Y_\delta$，取其唯一递增枚举 $x(0),x(1),\ldots$。将第 $n$ 项作为函数 $v_n(x)$（其余输入填默认值），得到实际序列 $([v_n]_W)_{n<\omega}$，严格递增且在 $[\sup]_W$ 中共尾：给定 $[h]_W<[\sup]_W$，在大集上有 $h(x)<\sup x$ 且 $x\in Y_\delta$。于是对每个这样的点有最小 $n$ 使 $h(x)<v_n(x)$，由可数完备性某个固定的 $n$ 见证模 $W$ 的严格上界。故
$$\operatorname{cf}(k(\delta))=\omega,\qquad k(\delta)>\delta.$$
后一项因为 $k$ 固定 $\delta$ 以下所有序数，而 $\delta$ 在 $V$ 中是真正则不可数基数。

这既说明确实从样本提升得到一个在序数层上第一次于 $\delta>\lambda$ 移动的因子映射，也说明**不能把它直接当成真秩段之间足够高的初等嵌入**：后者会保持 $\delta$ 的真实正则性，而这里真实共尾数已经变为 $\omega$。即使在某些超幂结构中恢复初等性，目标内模型对 $k(\delta)$ 的内部正则性也与 $V$ 的真实共尾数不同。将这个映射升格成第 1 节的条件 A 是一个需要独立论证的步骤，而按这种原样序数作用直接升格实际上不可能。


## 10. 可数共尾数层的所有高完备测度有更小的统一上界

前节通过用户 Q5.1 的统一 Scott 界控制样本原子投影族。实际上，在序数层上可以用一个独立的更强界，且这个界针对所有足够完备的测度，不仅是样本原子的投影。

固定足够高的 almost extendible 基数 $\eta$，使 Goldberg Lemma 3.6 的良基细超滤子构造适用于完备性至少 $\eta$ 的序数超滤子（如第 4、9 节）。对正则 $\delta>\eta$，令 $\mathcal E(\eta,\delta)$ 为所有在 $\delta$ 上 $\eta$-完备且延拓 $\omega$-club 滤子的超滤子。这是可良序集合。

取足够高的秩段自嵌入 $j$，临界点 $c<\lambda$，并固定 $\eta,\delta$。可以按 Q5.1 使用标记秩段固定指定的序数参数；也可取高极限秩段中的自应用后期，在每个指定序数最终固定而临界点仍低于 $\lambda$ 的情况下取得该见证。取秩段时留出足够有限秩余量以包含所有下述对象及绝对计算完备性、正规滤子基和良序型。

令 $D=\operatorname{Fix}(j)\cap\delta$。如 Q5.1 第 1 节，$D$ 为 $\omega$-闭无界集。对任意 $U\in\mathcal E(\eta,\delta)$ 及任意 $A\subseteq\delta$，$D$ 既属于 $U$ 也属于 $j(U)$（后者由元素性仍延拓同一 $\omega$-club 滤子），且 $j(A)\cap D=A\cap D$。故
$$A\in U\iff j(A)\in j(U)\iff A\in j(U).$$
因此 $j(U)=U$，不仅是对像中集合的反像相同。这里 $D$ 虽由外部给定 $j$ 定义，但作为 $\delta$ 的子集属于所选秩段，可用真实 $\omega$-club 性。

由 $\eta,\delta$ 固定，$j(\mathcal E)=\mathcal E$，且其逐项固定。取真实双射 $b:\tau\to\mathcal E$，其中 $\tau=|\mathcal E|$ 是初始序数。这张双射可包含在足够高秩段（其秩界可预先由 $\delta$ 及 $\mathcal E$ 计算），则 $j(b):j(\tau)\to\mathcal E$ 仍为双射且在 $j[\tau]$ 上已遍历全部 $\mathcal E$。由单射性得到 $j[\tau]=j(\tau)$。若 $\tau\ge c$，则 $c\in j(\tau)$，却 $c\notin j[\tau]$，矛盾。于是
$$
\boxed{|\mathcal E(\eta,\delta)|<c<\lambda.}
$$

这与 Goldberg 对薄平稳集原子的少量性结果一致，也是对本路线更精确使用的直接固定性计算。注意：任意延拓普通 club 且集中于 $S^\delta_\omega$ 的超滤子都延拓 $\omega$-club 滤子（取 $\omega$-club 的普通闭包，再与 $S^\delta_\omega$ 交）。所以它们也受同一数量界约束。一般集中于较高共尾数的测度不满足这项固定性证明。

因此第 9 节的原子投影提升定理可以只使用 Q5.1 的原子性，而无需再使用 Q5.1 的统一 Scott 界来控制投影族的长度：所有 $U_b$ 都属于 $\mathcal E(\eta,\delta)$，故用小于预先固定的 $\lambda$ 的良序长度调用 Goldberg 2.24，即可取独立于 $\delta$ 的收集秩界。这并没有得到原题所需的真实正则闭包点，也不保证这些少量测度必有一个集中在真实正则基数上。


## 11. 条件 A 的实际强度高于单纯的 Q5.2

这里解释为什么从第 1 节的移动正则闭包点反证原猜想虽然很直接，却可能比原问题本身更强。

假设某个足够高、对以下所有正则性和平稳性判定都绝对的初等嵌入 $j$ 具有条件 A 的一个见证。对**同一个** $j$ 取满足
$$\lambda<\kappa,\qquad \kappa\text{ 为正则},\qquad
j[\kappa]\subseteq\kappa<j(\kappa)$$
的最小 $\kappa$。以 $\kappa$ 为种子定义导出超滤子
$$ U=\{A\subseteq\kappa:\kappa\in j(A)\}.$$
由第 1 节的反射计算，$U$ 包含所有普通 club 并且 $\operatorname{Reg}\cap\kappa\in U$。不要假定这个导出超滤子的完备性达到 $\kappa$；这里只用超滤子性质和包含 club 的事实。

令 $E=\{\alpha<\kappa:j[\alpha]\subseteq\alpha\}$。这是 $\kappa$ 中真实闭无界集：闭性直接，上方任给起点取单调的闭合上界并迭代 $\omega$ 次，由 $\kappa$ 的正则性及 $j[\kappa]\subseteq\kappa$，所得仍小于 $\kappa$。在 $E\cap\operatorname{Reg}\cap(\lambda,\kappa)$ 的每个点，$j$ 必固定该点，否则由最小性产生更小的 A 见证。因此真正的固定点集 $D=\{\alpha<\kappa:j(\alpha)=\alpha\}$ 属于 $U$（因为端点之下的尾集和 $E,\operatorname{Reg}$ 都属于 $U$）。

对于任意 $A\in U$，定义实际平稳反射迹
$$\operatorname{Tr}(A)=\{\alpha<\kappa:\alpha\text{ 为不可数正则且 }
A\cap\alpha\text{ 在 }\alpha\text{ 内平稳}\}.$$
则
$$\boxed{\ A\in U\ \Longrightarrow\ \operatorname{Tr}(A)\in U.\ }$$
证明：$A\cap D\in U$，所以在 $\kappa$ 内平稳。对每个 $\alpha\in A\cap D$，$j(\alpha)=\alpha$ 且 $j(\alpha)\in j(A)$。所以 $A\cap D\subseteq j(A)\cap\kappa$，从而 $j(A)\cap\kappa$ 真正平稳。目标秩段正确计算 $\kappa$ 以及其所有 club，故 $\kappa\in j(\operatorname{Tr}(A))$；按导出超滤子定义即得结论。

特别取 $A$ 为 $\kappa$ 以下真实正则基数，$\operatorname{Tr}(A)$ 恰为其下的真实弱 Mahlo 基数集合。因此对这一最小 A 见证，$\kappa$ 本身不仅弱 Mahlo，而且有平稳多的弱 Mahlo 基数在其下，且 $\lambda$ 可从这组点中过滤掉。迭代有限次迹反射可得到每个有限弱 Mahlo 迭代层都为 $U$-大集。**故路线 A 不能仅理解成与原问题等价的改写：若成功，它给出明显更强的性质。** 这提示应同时探索只证明第一次平稳反射的更弱 B 路线。此处没有从秩伯克利假设取得条件 A 的存在性。


## 12. 统一测度数量界推广到每一个固定共尾数层

固定足够高的 $\eta$ 和正则 $\delta>\eta$，以及任意一个无限正则 $\rho<\delta$。令 $\mathcal E_\rho$ 为 $\delta$ 上所有 $\eta$-完备、延拓普通 club 滤子、且集中于 $S^\delta_\rho=\{\alpha<\delta:\operatorname{cf}(\alpha)=\rho\}$ 的超滤子所成的集合。第 10 节的可良序化和小数量界可推广到这里，不局限于 $\rho=\omega$。

取高秩自嵌入 $j$，临界点 $c<\lambda$，并固定 $\eta,\delta,\rho$。固定有限组序数参数可沿用标记秩段方案：将该元组及 $\lambda$ 用规范序数码编码，再以其 aleph 索引的一个初始序数作唯一秩段标记，令它及所解出的原参数固定；留有足够的秩余量以保证有关绝对性。令 $C=\{\alpha<\delta:j[\alpha]\subseteq\alpha\}$ 为普通 club。

对任意 $\alpha\in C\cap S^\delta_\rho$，只在这个单点上取一条真实严格递增共尾列 $f:\rho\to\alpha$。由于 $j(\rho)=\rho$，$j[\rho]$ 在 $\rho$ 内共尾，即使 $\rho$ 可以高于 $c$。故 $j(f)$ 在 $j[\rho]$ 上的限制仍共尾于 $j(\alpha)$。各个像 $j(f(i))<\alpha$，从而 $j(\alpha)\le\alpha$。序数单调性给出等号。这不要求选择整个共尾列族，也不要求 $j$ 逐点固定 $\rho$。

因此 $C\cap S^\delta_\rho$ 逐点固定，且对任意 $U\in\mathcal E_\rho$，集合 $C\cap S^\delta_\rho$ 同时属于 $U,j(U)$。正如第 10 节，$A\cap C\cap S^\delta_\rho=j(A)\cap C\cap S^\delta_\rho$ 给出 $j(U)=U$。集合 $\mathcal E_\rho$ 本身由三个固定序数参数定义，故也固定。用 Goldberg Lemma 3.6 可良序性及原双射论证，得到
$$\boxed{|\mathcal E_\rho|<c<\lambda\qquad
\text{对每个无限正则 }\rho<\delta.}$$

由此在 $\delta$ 不弱 Mahlo 的情形，每个正规 $\delta$-完备非主超滤子都集中于某一个真实奇异共尾数层（由第 3 节的压低共尾数论证）；对每一层高完备的候选测度数严格小于 $\lambda$。这是比此前仅研究 $S_\omega$ 更全面的控制。对全体层求并时，各层本身仍可能有不同的固定参数和不同的临界点；不能不经选择就任意拼接层的枚举，也没有证明某一层的正规测度存在矛盾。


## 13. 正规测度的 HOD 参数轨迹本身属于内模型

第 6 节所得内模型强 Mahlo 性还可加强到内模型可测性。这里使用 Goldberg 的 [Lemma 4.6、Proposition 4.8](https://arxiv.org/pdf/2106.05916v3#page=18) 的 Ketonen 秩固定性；有关参数 HOD 中测度可及性的其他结果参见 Goldberg [Even ordinals and the Kunen inconsistency, Theorems 5.16(3), 5.17(3)](https://math.berkeley.edu/~goldberg/Papers/EvenOrdinalsAndTheKunenInconsistency.pdf#page=40)。下面论证只用本篇固定的高完备测度与 ZF 的良序收集结果，不主张首次获得一般 HOD 测度轨迹定理。

取第 4 节的一个足够高真实正常 $\kappa$-完备、非主、良基超滤子 $U$，及任意单个集合参数 $x$。记 $M=\mathrm{HOD}_x$。令 $\xi=|U|_k$ 为其 Ketonen 秩，并令
$$
\mathcal A=\{W\text{ 是 }\kappa\text{ 上 }\kappa\text{-完备良基超滤子}:|W|_k=\xi\}.
$$
由于 $\kappa$ 取得足够高，Goldberg Lemma 3.6 使 $\mathcal A$ 可良序。由 4.6/4.8，取足够高 Σ1 正确秩段的自嵌入 $j$，临界点 $c<\lambda$，固定 $\kappa,\xi$，则逐点固定 $\mathcal A$ 且 $j(\mathcal A)=\mathcal A$。可取最小秩伯克利基数固定的充分高正确秩段，再用自应用的最终序数固定性取得有限个指定参数固定。由第 10 节相同的双射满像论证，
$$|\mathcal A|<c<\lambda<\kappa.$$
设
$$\mathcal T=\{W\cap M:W\in\mathcal A\}.$$
这是从 $\mathcal A$ 取得的可良序像，也有外部势小于 $\kappa$；这些轨迹暂不假定属于 $M$。但每个轨迹的成员都是 $M$ 内的 $\kappa$ 的子集。

$M$ 作为单参数遗传序数可定义内模型，对其集合有使用参数 $x$ 的规范序数可定义良序。对每一对不同轨迹，在它们的对称差中，按这个良序取首个 $M$ 中的 $\kappa$ 的子集，使二者分离。把所有这样的分离集收成 $D$。$D$ 由序数参数 $\kappa,\xi$ 及 $x$ 唯一定义，其所有成员属于 $M$，故 $D\in M$；且 $|D|\le|\mathcal T\times\mathcal T|<\kappa$（这里在外部使用可良序性）。

真正的 $U$ 对 $D$ 索引的交封闭：在外部取一次 $D$ 的长度小于 $\kappa$ 的枚举，对每个 $d\in D$，若 $d\in U$ 就取 $d$，否则取 $\kappa\setminus d$，由完备性取非空交并取一个 $\alpha<\kappa$。因此真实轨迹 $t=U\cap M$ 是 $\mathcal T$ 中唯一满足
$$\forall d\in D\quad(d\in t\iff\alpha\in d)$$
的成员。唯一性因 $D$ 区分任意两个不同轨迹。故 $t$ 也是由 $x$ 和有限个序数参数 $\kappa,\xi,\alpha$ 唯一定义；它的所有元素属于 $M$，所以
$$\boxed{U\cap \mathrm{HOD}_x\in\mathrm{HOD}_x.}$$
该集合是 $M$ 的实际 $\kappa$-完备正规非主超滤子，因为每个内部家族/压低函数也是外部家族/函数，其相应决定由 $U$ 给出。因而在当前 ZF+rank Berkeley 背景中任意足够高的真实可测 $\kappa$（先按第 4 节正规化所得测度）都同时在每个固定参数内模型 $\mathrm{HOD}_x$ 中可测。这里没有假定全宇宙 $U$ 本身 OD，也没有把外部任意子集与内模型的全部子集混同。

这同时给出一个更强的**内部反例于朴素转移**：取第 7 节任意高的奇异 $\mu$，及其真实可测后继 $\kappa=\mu^+$。$\kappa$ 在任意 $\mathrm{HOD}_x$ 中都可测，却在 $V$ 中必不弱 Mahlo，因为 $V$ 中 $\kappa$ 以下的正则基数全部不超过 $\mu$。所以甚至证明这么强的内模型结论，也不能把同一个 $\kappa$ 自动当成 Q5.2 的见证。需要产生另一个真实正则极限，或者进一步的外部共尾性覆盖。


## 14. 共尾列的纤维测度统一化也受到同样的阻碍

第 3 节的小候选条件不是唯一可能的选择替代。设正规 $\kappa$-完备非主测度 $U$ 集中于真实固定共尾数 $\rho<\kappa$ 的奇异层。对 $\alpha$ 属于此层，令 $X_\alpha$ 为所有严格递增的共尾 $\rho$ 列的空间。即使不要求选一个实际列，若能在某个 $U$-大集 $A$ 上统一给出 $X_\alpha$ 上的 $\rho^+$-完备超滤子 $K_\alpha$（允许非主且支撑很大），也会推出矛盾。

事实上，对单个 $\alpha\in A$，暂取一次真实共尾列 $t:\rho\to\alpha$。对每个 $i<\rho$，集合
$$\{s\in X_\alpha:s(i)\le t(\xi)\},\qquad \xi<\rho,$$
覆盖 $X_\alpha$；由 $\rho^+$-完备性，有某个 $\xi$ 使相应集合属于 $K_\alpha$。令 $b_\alpha(i)$ 为最小的 $\beta<\alpha$ 使 $\{s:s(i)\le\beta\}\in K_\alpha$。这一最小值的定义不需要预先选择 $t$。由 $\rho^+$-完备性对所有 $i<\rho$ 的这些大集取交，可在交中得到一条 $s$。因 $s$ 共尾于 $\alpha$ 且逐点不超过 $b_\alpha$，故 $b_\alpha$ 也是实际共尾函数。于是统一的 $K_\alpha$ 族会统一定义一族 $b_\alpha$，与第 3 节的正规压低论证矛盾。

特别在第 7 节的任意高可测后继 $\kappa=\mu^+$，正规化 $U$ 必集中于某一真实奇异共尾数层，这里的禁止是无条件的背景后果。若使用第 9 节那种样本测度提升，也不能把它分解为满足上述完备性的统一纤维积分系统。这里排除的是统一给出这些对象（即使允许测度依赖 $\alpha$），不排除每个单独纤维包含一个主超滤子或其他适合的测度。

### 真闭奇异基数的可测后继处，参数秩的准确阈值

在第 7–8 节设 $\mu$ 为真闭奇异基数，$\kappa=\mu^+$ 可测且有正规 $U$。对 $U$-几乎每个 $\alpha\in(\mu,\kappa)$，有固定真实共尾数 $\rho<\alpha$，但每个 $x\in V_\mu$ 的 $\mathrm{HOD}_x$ 都把 $\alpha$ 计算为正则（第 8 节在 $\mu$ 个低秩层之间的交封闭性）。另一方面，对于每个单独的 $\alpha\in(\mu,\kappa)$，均有一个 $x\subseteq\mu$，使它的某条真实最短共尾列属于 $\mathrm{HOD}_x$。

后一断言的构造不要求全域选择。逐点取一次双射 $e:\mu\to\alpha$ 和一条真实共尾列 $f:\rho\to\alpha$。将 $e$ 拉回的 $\mu$ 上的良序、以及 $e^{-1}\circ f$ 的函数图，用 $\mu$ 的规范有限配对编码为同一个子集 $x\subseteq\mu$。这里 $\rho\le\mu$。$\mathrm{HOD}_x$ 在序数参数下解码良序，取其内部序型坍缩，得到 $e$ 以及 $f$。故其共尾数计算与真实 $\rho$ 相同。于是对上述 $U$-大集的 $\alpha$，最小可见短共尾列的单参数秩恰为 $\mu$：任意更低秩失败，只增加到 $\mathrm{rank}(x)=\mu$ 就逐点成功，但仍不能统一选择这些码。

### 相同种子上的内超积不保真环境共尾函数

取第 13 节的内测度 $t=U\cap M\in M$，$M=\mathrm{HOD}_x$，以及外部环境共尾函数 $r_\kappa:\kappa\to\kappa+1$、$r_\kappa(\alpha)=\operatorname{cf}^{V}(\alpha)$（按需要给 $0$ 处固定默认值）。其图由序数参数 $\kappa$ 及真实共尾数定义，故属于 $\mathrm{HOD}\subseteq M$。在上述正常 $U$ 选出真实奇异层 $\rho$ 时，普通 ZFC 内超积 $i_t$ 的恒等种子为 $\kappa$。由于 $\{\alpha:r_\kappa(\alpha)=\rho\}$ 属于 $t$（它也是 HOD 集合），有
$$i_t(r_\kappa)(\kappa)=\rho<\kappa=\operatorname{cf}^{V}(\kappa).$$
这不是内超积错误：$r_\kappa$ 原本就是环境 $V$ 的共尾数图，不是 $M$ 内部的共尾数图。这给出不能把这种内模型初等嵌入原样视为保持环境共尾性的真实秩段嵌入的具体单点证据。

反过来，若能找到某一个高正规测度，使内超积在同一个种子 $\kappa$ 上有 $i_t(r_\kappa)(\kappa)=\kappa$，则其测度大集里是 $r_\kappa(\alpha)=\alpha$ 的点（若常值 $\kappa$ 不出现，则相应地用比较恒等函数的等价类陈述：$[r_\kappa]_t=[\mathrm{id}]_t$），得到 $U$ 集中于真实正则基数，完成 Q5.2。对高可测后继，上述失败可无条件发生；所以只证明内测度的存在或只证明普通内初等性仍不足够。


## 15. Q5.1 的纸面推广：长度低于最小秩伯克利基数的样本

以下依照 [Q5.1 纸面证明固定版本](https://github.com/Infinilux/goldberg-q5-1/blob/988b4c1350d4914679aff3990f533614d44fd081/goldberg-q5-1.md) 逐步推广。假设 $\lambda$ 为最小秩伯克利基数。对任一无限真实正则 $\rho<\lambda$ 及充分高的真实正则 $\delta$，定义
$$X_{\delta,\rho}=\{x\subseteq\delta:\operatorname{ot}(x)=\rho\}.$$
这里 $C\subseteq\delta$ 是 $\rho$-club 意味着它无界且对长度恰为 $\rho$ 的严格递增序列在 $\delta$ 以下的上确界闭合。研究由 $X(C,\rho)=\{x\in X_{\delta,\rho}:x\subseteq C\}$ 生成的滤子 $F_{\delta,\rho}$。目标是证明其原子性。**这是纸面推广，不是当前 Lean 的已验证声明。**

1. **真滤子。** 任两个 $\rho$-club 的交仍为 $\rho$-club：从任意起点递归 $\rho$ 步，每步依次在两集合中取超过此前上界的最小点，在末端两条长度 $\rho$ 的递增子列有同一上确界，且该上确界小于 $\delta$。于是在两集合中。有限交同理，每个无界集按最小点递归均含序型 $\rho$ 的样本。

2. **商的逐点固定。** 用 Q5.1 §1 的标记高秩段固定 $\delta$，对给定 $\gamma<\lambda$ 选择临界点高于 $\max\{\gamma,\rho\}$ 的自嵌入 $j$。$D=\operatorname{Fix}(j)\cap\delta$ 无界。若一条长度 $\rho$ 的增序列逐点固定，因临界点大于 $\rho$，其域及各下标固定，故其上确界固定。因此 $D$ 是 $\rho$-club。任意 $x\in X(D,\rho)$ 的唯一增枚举也全固定，从而 $j(x)=x$。于是任意 $A\subseteq X_{\delta,\rho}$ 与 $j(A)$ 在 $X(D,\rho)$ 上一致，$Q=\mathcal P(X_{\delta,\rho})/I$ 逐项固定。Q5.1 的 Scott 家族、最小坏对反射随之原样适用，参数 $\rho$ 也固定。统一 Scott 界和 Y-闭 almost extendibility（Goldberg Theorem 2.9 及其证明）可选取同一个足够高的 $\theta>\lambda$，独立于后续的 $\delta,\rho$，因为这里每个 Scott 家族仍满足同一类「$\lambda$ 为 Y-闭 rank Berkeley」条件。

3. **低域的参数保持及商覆盖。** 取 $Y\in V_\theta$ 及双射 $Y\to Q$。依 Q5.1 §2 取得 $\pi:V_{\bar a}\to V_a$、$\bar a<\theta$，固定一个编码 $\rho$ 与超过 $\operatorname{rank}(Y),\rho$ 的低秩界的序数，以及将全部所需数据 $(\rho,\delta,A,Y,b)$ 置于值域。固定该编码使 $\bar\rho=\rho$。沿用原稿的闭参数推导 $\pi[\bar Q]=Q$。两端为真实极限秩段，相关 $\bar\delta,\delta$ 为正则且大于 $\rho$；所有实际长度 $\rho$ 的函数/序列图、样本增枚举、club 性质、滤子/商及超滤子均在相关 $\bar\delta,\delta$ 以下增加固定有限秩可表示，因此各两端计算绝对。不要求 $\pi$ 对任意外部 $\rho$-长序列闭合；这里样本固定的关键是第 2 步的高自嵌入，而不是给向下 $\pi$ 偷加同样的逐点固定前提。

4. **共同 club 与原子。** 令 $K$ 是所有源 $\rho$-club 的 $\pi$ 像的交。由源索引族在低于 $\theta$ 的秩段、取 $\delta$ 高于另一个 almost-supercompact 基数 $\eta>\theta$ 后的真实 Lindenbaum 界，任一 $\xi<\delta$ 之后各像 club 的最小点共同有界。取这张逐点界函数的普通 club 闭包点集。其每一个共尾数恰为 $\rho$ 的点是所有像 club 的积点，并且因它们的 $\rho$-闭性而属于它们。此类闭包点无界（在普通 club 内严格递归 $\rho$ 步取上确界），所以 $K$ 无界，且自然 $\rho$-闭。于是等价的源样本集的像，在 $X(K,\rho)$ 上逐点一致，原稿代表截面 $R(q)$ 的定义可原样使用。再取正集 $A$ 与 $X(K,\rho)$ 的公共样本 $x$，令 $\bar D=\{\bar B:x\in\pi(\bar B)\}$。它是真实源超滤子；由 $\pi[\bar Q]=Q$，对任一源 $\bar Q$-索引的 $\bar D$-大集族，像的每项都包含实际种子 $x$，故 $\bar D$ 对该索引交封闭。施 $\pi$ 后得目标 $Q$-索引交封闭超滤子，包含 $A,F_{\delta,\rho}$。交掉超滤子中的全部代表 $R(q)$ 正如原稿 §4，得到 $A$ 下的一个正原子。

所以在使用这一纸面推广时，可得到同一个充分高的正则域阈值，对所有无限正则 $\rho<\lambda$ 的序型 $\rho$ 样本滤子原子。第 9 节的样本提升也可以重新做在固定这一 $\rho$ 层上（其测度家族数量界用第 12 节）。这仍没有提供统一的纤维共尾列；第 14 节甚至排除相应高完备纤维测度的统一化。

**精确阈值障碍。** 若 $\rho\ge\lambda$，即使选 $j(\rho)=\rho$ 且 $j(\delta)=\delta$，也不再能采用第 2 步：令 $c=\operatorname{crit}(j)<\lambda$。任取序型 $\rho$ 且属于 $\operatorname{Fix}(j)$ 的样本 $x$，其增枚举 $e:\rho\to x$ 的像 $j(e)$ 在 $j[\rho]$ 处已遍历整个 $x$，但 $c\in j(\rho)\setminus j[\rho]$。由注入性，$j(e)(c)\in j(x)\setminus x$。因此对这些样本恰有 $x\subsetneq j(x)$，不是仅仅无法肯定逐项相同。这个障碍针对原商固定证明，不证明更高序型样本不能通过其他方法建立原子性，也不证明 Q5.2 的否定。


## 16. 高后继测度的共尾数集中层可以跨无界多高度统一

这是从已有高可测后继定理出发的正向归约，而非政策性地假定这些测度来自同一个共尾数层。

令 $K$ 为 Goldberg Theorem 3.13 的可定义闭无界类，充分高的 $\mu\in K$ 或其后继可测。可取真实 almost-supercompact 基数的相应闭无界类。固定一个无限真实正则 $\vartheta$（例如 $\omega$）。只考察足够高的 $\mu\in K$ 且 $\operatorname{cf}(\mu)=\vartheta<\mu$，此时 $\delta=\mu^+$ 必可测，第 4 节提供正规的 $\delta$-完备非主测度。$\delta$ 以下的真实正则基数有界于 $\mu$，故该正规测度必集中在奇异点，继而由正规性给出某个真无限正则 $\rho\le\mu$ 作为其固定共尾数层。因为 $\mu$ 奇异，$\rho<\mu$。

对这样的 $\mu$，定义 $r(\mu)$ 为存在某个上述正规测度集中于 $S^{\mu^+}_\rho$ 时的**最小** $\rho$。这是一阶可定义的严格压低类函数；不选择各 $\mu$ 的测度。

如果每个固定 $\rho$ 的纤维都在全宇宙有界，则置 $b(\rho)$ 为这个纤维的规范最小严格上界，空纤维取 0。对任意给定集合大小的序数段，替换公理取得这些界。递归构造严格递增的 $\vartheta$ 长序列 $(\mu_i)_{i<\vartheta}$ 在 $K$ 中，从充分高的起点出发，每步取在 $K$ 中高于此前所有界的最小序数，尤其保证
$$\mu_{i+1}>\sup_{\rho\le\mu_i}b(\rho).$$
在极限步骤仍用可定义的最小严格上界选择后续 $K$ 点，不需要类选择。令 $\mu=\sup_{i<\vartheta}\mu_i$；闭性给出 $\mu\in K$，$\vartheta$ 的真正则性及序列严格上升给 $\operatorname{cf}(\mu)=\vartheta$。于是 $r(\mu)<\mu$，取某个 $i<\vartheta$ 使 $r(\mu)\le\mu_i$，便有
$$\mu<b(r(\mu))<\mu_{i+1}<\mu,$$
矛盾。

因此存在**同一个真实无限正则 $\rho$**，对于任意高的 $\mu\in K$、$\operatorname{cf}(\mu)=\vartheta$，其纤维中都有出现（准确地说：这些 $\mu$ 中的某个无界子类有 $r(\mu)=\rho$），相应的真实可测后继具有集中于 $S_\rho^{\mu^+}$ 的正规测度。亦可预先把 $K$ 与任意一个可定义的类 club 相交，再得同样结论。本证明使用可定义界和替换，不引用未经选择的类 Fodor 引理。没有证明得到的固定 $\rho$ 必小于 $\lambda$，更没有证明某一测度落到真实正则基数上。此归约将原先「每个高处可能不同的奇异共尾数层」加强到可固定工作于一个真实 $\rho$ 的无界高处情形。

## 17. 有限层正规 Fubini 取样不能创造真实正则支撑

给定真实不可数正则 $\kappa$ 和 $\kappa$ 上的有限组一致正规超滤子 $U_0,\ldots,U_{n-1}$，令 $W$ 为按坐标顺序的有限 Fubini 积。这里正规采用压低函数的版本，不默认不同测度相同。对任何 $f:\kappa^n\to\kappa$，若 $f_*W$ 延拓普通 club 滤子，则它已等于某个 $U_i$。

证明按 $n$ 归纳。取普通 club
$$C=\{\gamma<\kappa:\gamma\text{ 为极限且 }f[\gamma^n]\subseteq\gamma\}.$$
无界性由 $\kappa$ 正则、有限序数积的良序大小小于 $\kappa$ 与通常闭包迭代给出。$W$-几乎处处各坐标严格递增（固定前缀后用后一测度的一致性），且 $f(x)\in C$（因假设 $f_*W$ 包含 $C$）。于是 $f(x)\le x_{n-1}$，否则所有坐标低于 $f(x)$，与其作为 $C$ 中闭包点矛盾。若等号在 $W$-大集上成立，投影便为 $U_{n-1}$。否则按 Fubini 定义，对几乎所有前缀，末坐标中 $f(x)$ 是一个压低函数。由 $U_{n-1}$ 的正规性，它在末坐标上有唯一模测度常值 $g(x\restriction(n-1))$；唯一性使整个 $g$ 可以规范定义，未适用前缀补默认值，没有选择公理。因而原投影等于前 $n-1$ 维的 $g$ 投影，使用归纳假设即可。零维常值投影不包含所有 club，完成证明。

若允许最后所用的正规一致测度随前缀变化，但每个节点所用的测度始终集中在真实奇异序数上，同样的归纳说明：任何这种有限深取样核及任意确定性 $f$ 都不能产生同时含所有 club 和真实正则基数的超滤子。等于末坐标时，其边际虽可能是若干测度的混合，仍集中在奇异序数上；严格小于末坐标时用正规性消去该层。这个结论并不排除非 Fubini 耦合、无限深样本或从秩伯克利得到的其他独立测度。


## 18. B 路线的小候选容量阈值从 $\rho$ 放宽到 $\alpha$

第 3 节的充分条件要求候选族不能满射到固定共尾数 $\rho$。借正规性可以提出一个严格更弱、点对点变化的要求：在某个大集上，统一提供非空共尾列的候选族 $B_\alpha$，且它**不能满射到 $\alpha$ 自身**。这也足以完成该层的反证。

更精确地，设正规 $\kappa$-完备非主 $U$ 集中于真实固定共尾数 $\rho<\kappa$ 的奇异层。若在一个 $U$-大集 $A$ 上，已统一给出非空集合 $B_\alpha\subseteq{}^\rho\alpha$（每一元素共尾于 $\alpha$），则存在固定 $i<\rho$，使对 $U$-几乎每个 $\alpha\in A$，
$$
T_{\alpha,i}=\{s(i):s\in B_\alpha\}
\quad\text{的递增序型恰为 }\alpha.
$$

证明。反设对每个 $i<\rho$，$T_{\alpha,i}$ 的递增序型在 $U$-大集上严格小于 $\alpha$（序型总不超过 $\alpha$）。如果某个固定 $i$ 上 $T_{\alpha,i}$ 在 $\alpha$ 中无界是 $U$-常见的，则将这两条件相交，在此大集上用 $U$ 正规性压低 $\alpha\mapsto\operatorname{otp}(T_{\alpha,i})$。得到同一个 $\tau<\kappa$，使这些真实无界的 $T_{\alpha,i}$ 递增序型恰为 $\tau$。取其**唯一**的递增枚举，就统一得到一族长度 $\tau$ 的共尾函数。第 3 节的逐坐标压低与 $\kappa$-完备取交适用于任意固定 $\tau<\kappa$，立即矛盾。

因此每个 $i$ 都在 $U$ 大集上有 $T_{\alpha,i}$ 有界。以 $\kappa$-完备性取这 $\rho$ 项交，令 $b_\alpha(i)=\sup T_{\alpha,i}<\alpha$；由于每个 $B_\alpha$ 非空并含真实共尾函数，这又得到一族 $\rho$-长的统一共尾函数，矛盾。

故某个固定 $i$ 上有上述序型等于 $\alpha$，由求值映射到 $T_{\alpha,i}$ 再接唯一的序型同构，得到
$$\boxed{B_\alpha\twoheadrightarrow\alpha
\quad\text{在一个 }U\text{-大集上成立}.}$$

相应地，若在任何一个第 4 节获得的高正规测度的奇异集中层上，可以规范构造 $U$-多的非空 $B_\alpha$ 且 $\alpha$ 不为 $B_\alpha$ 的满射像，则该奇异层不可能集中，完成 Q5.2。这比原先的 $\rho$ 阈值要求严格弱。对后继 $\kappa=\mu^+$，在 $\alpha\in(\mu,\kappa)$ 时，其容量阈值从可能很小的固定 $\rho$ 提高到了 $\mu$（$\alpha$ 与 $\mu$ 等势）。目前仍缺一个从秩伯克利的收集引理推出这样的逐纤维容量界的独立论证；全体候选族的单次收集大小界，并不自动给各纤维的这种更小界。


### 加强：同一个真实全局坐标集的初段

在第 18 节条件下，规范定义
$$T_i=\{\xi<\kappa:\{\alpha\in A:\xi\in T_{\alpha,i}\}\in U\}.$$
对每个 $i$，$T_{\alpha,i}=T_i\cap\alpha$ 在 $U$ 大集上成立；否则取最小不同点并按正规性压低为固定的 $\xi$，违背 $T_i$ 的定义。对 $\rho$ 个 $i$ 取交，得到同时的相合性。

由于每个 $B_\alpha$ 含真实共尾列，$\bigcup_{i<\rho}T_i$ 无界于 $\kappa$。由 $\kappa$ 正则及 $\rho<\kappa$，至少一个固定 $T_i$ 无界。取其递增枚举及逆像的普通闭包点，则 $\operatorname{otp}(T_i\cap\alpha)=\alpha$ 在 club 上成立，还原第 18 节。因此候选纤维的容量下界不仅是点对点的序型；在大集上，它确来自同一个真实全局无界集的初段。

## 19. 弱正规性和「不集中于任何固定共尾数层」本身不足够

这里弱正规仅表示压低函数在大集上有界，而不是正规性要求的在大集上常值。

选取足够高的真秩自嵌入 $j$，临界点 $c<\lambda$，固定一个高界 $\gamma>\lambda$；定义域容纳 $\gamma$ 之后至少 $\lambda+1$ 个真实正则基数及相关秩数据。令 $r(i)$ 为其后的第 $i$ 个真实正则基数，$\kappa=r(c)$ 为第一被移动的高正则。由第 2 节，$\kappa$ 不弱 Mahlo，且不是 $j$ 的闭包点。设 $\sigma=\sup j[\kappa]$。$j[\kappa]$ 递增且序型 $\kappa$，故 $\operatorname{cf}(\sigma)=\kappa$。由于 $j(\kappa)>\kappa$ 是真实正则，$\sigma<j(\kappa)$；又因 $\kappa$ 非闭包点，有 $\sigma>\kappa$。所以 $\sigma$ 是真实奇异序数。

种子 $\sigma$ 导出的超滤子 $W=\{A\subseteq\kappa:\sigma\in j(A)\}$ 是一致、$c$-完备，且延拓普通 club 滤子（任一 club $C$ 的 $j[C]$ 共尾于 $\sigma<j(\kappa)$，故 $\sigma\in j(C)$）。它也弱正规：若 $f$ 在 $W$-大集上压低，则 $j(f)(\sigma)<\sigma$，可取 $\xi<\kappa$ 使 $j(f)(\sigma)<j(\xi)$，于是 $f$ 在 $W$-大集上有界于 $\xi$。它集中于真实奇异序数，因为 $\sigma$ 真奇异。

但 $W$ 不集中于**任何一个**固定的真实共尾数层。令 $D$ 是由 $c$ 导出的临界点正规非主测度。令 $r_0=r\restriction c$。因 $j(r_0)(c)=r(c)=\kappa=\operatorname{cf}(\sigma)$，对每个 $B\subseteq\kappa$ 有
$$ (\operatorname{cf}\restriction\kappa)^{-1}(B)\in W
\quad\Longleftrightarrow\quad
\kappa\in j(B)
\quad\Longleftrightarrow\quad
r_0^{-1}(B)\in D.$$
所以共尾函数的推前测度恰为 $(r_0)_*D$，而 $r_0$ 单射、$D$ 非主，故所有固定共尾数纤维在 $W$ 中都小。按 $r_0$ 的值域取索引（其他点填 0）可再把 $W$ 投影回 $D$，故 $W$ 不能是 $c^+$-完备；这里没有把它冒充高度完备正规测度。

此外可在任意高完备性取得另一个、**不宣称弱正规**的例子：给定任意界，取真可测 $\theta$ 超过它及其 $\theta$-完备非主测度 $D$。先选 $\theta$ 个互异真实无限正则数 $\rho_i$（正则类无界，按最小序数递归即可），再取足够高 almost-supercompact $\mu>\theta,\sup_i\rho_i$ 及真实正则 $\delta>\mu$。由 Goldberg 3.3 及 4.11，各 $S^\delta_{\rho_i}$ 平稳并含普通 club 滤子原子。其相应测度至少为 $\mu$-完备；Lemma 3.6 可良序化该 $\delta$ 上的这些高完备超滤子。依这个一次取得的良序，对每个 $i$ 规范取首个延拓 club 且含相应层的测度 $U_i$，无需为各层逐一作任意选择。令 $W=D\text{-}\lim_i U_i$，它 $\theta$-完备、一致、延拓全部 club 且集中在奇异层的并上。但任意固定共尾数层至多对应一个 $i$，所以没有一个固定层属于 $W$。典型层的索引函数把它投影回 $D$，故其完备性恰为 $\theta$。这说明单纯提高完备性并不替代正规性；两个例子分别陈述，不合并为一个未经证明的强例子。

以上是从秩伯克利假设取得的具体反例于更弱的自动推理规则，并不反驳 Q5.2。


## 20. 低秩所有参数同时可及的内测度

第 13 节的单参数内模型可测性可以进一步推广到真正包含整个有界秩层的内模型，而不用假定该内模型满足选择公理。

固定无限极限秩 $\zeta$。记 $N=\mathrm{HOD}(V_\zeta)$，这里定义为允许有限多个来自 $V_\zeta$ 的集合参数的遗传序数可定义内模型。有限元组可打包成同一 $V_\zeta$ 内的单个参数。$N$ 由序数 $\zeta$ 定义，且包含 $V_\zeta$。取足够高真实正规良基测度 $U$ on $\kappa$，额外令
$$\aleph(\mathcal P(V_\zeta\times\lambda))<\kappa.$$
给定 $\zeta$ 后，这个要求可由高处任意大的 $\kappa$ 满足（$\lambda$ 仍为最小秩伯克利）。沿用第 13 节同 Ketonen 秩且 $\kappa$-完备的测度族 $\mathcal A$，其真实大小小于 $\lambda$。

对每个 $x\in V_\zeta$，取第 13 节的规范分离集 $D_x$：每对不同的 $\mathcal A$ 在 $\mathrm{HOD}_x$ 内的迹，按该内模型的规范定义码顺序取首个分离集合。这个 $D_x$ 可按相同顺序枚举成序型小于 $\lambda$ 的序列（其外部势小于 $\lambda$，且 $\lambda$ 是初始序数）。由于枚举规则统一可定义，不需挑选任何一族枚举，集合
$$D=\bigcup_{x\in V_\zeta}D_x$$
有从 $V_\zeta\times\lambda$ 的一个子集来的显式满射。由上述 Hartogs 界及 Goldberg 3.5，$U$ 对 $D$ 索引取交封闭。于是可以一次取真实点 $\alpha<\kappa$，满足对全部 $d\in D$，$\alpha\in d$ 当且仅当 $d\in U$。

若两测度的 $N$-轨迹不同，某个 $N$ 中的 $\kappa$ 的子集区分它们；该集合由一个实际 $x\in V_\zeta$ 允许的定义给出（包含序数参数，有限低秩参数打包为一个），且其传递闭包属于相应 $\mathrm{HOD}_x$，因为它只是序数子集。因此这两个轨迹在这个单参数模型中已不同，被 $D_x$ 中的集合区别。故真实的
$$t=U\cap N$$
是在 $\{W\cap N:W\in\mathcal A\}$ 中唯一与实点 $\alpha$ 在所有 $D$ 的成员型相合的轨迹。$D$ 及该整个族的描述均由序数 $\zeta,\kappa,|U|_k$ 定义，不需要选取额外 $x$。所以 $t$ 是普通 OD 的集合（不声称它属于普通 HOD），而它的成员都属于 $N$，从而 $t\in N$。同第 13 节，它是 $N$ 中真实的正规 $\kappa$-完备非主超滤子。

所以对每个固定 $\zeta$，容纳整个 $V_\zeta$ 的非必有选择的内模型 $\mathrm{HOD}(V_\zeta)$ 也有任意高的可测基数，且其测度可取为真实测度的内部轨迹。这不是原题的 $V$-弱 Mahlo 性：我们尚未证明这些内模型满足秩伯克利，或计算高处共尾性正确。

### 同 Ketonen 秩测度的单个集合分隔参数

由同样的少量性还有一条简单结论。对 $\mathcal A$ 中的实际 $U$，各 $W\in\mathcal A\setminus\{U\}$ 对应非空集合 $U\setminus W$。它们可以用长度小于 $\lambda$ 的良序索引；应用 Goldberg 2.24，得到统一 Scott 秩有界（仅依赖 $\lambda$）的命中族 $\sigma$，过滤无关元素。取 $\kappa$ 高于其适用的 Hartogs 闭合界，$U$ 对 $\sigma$ 指标交封闭，令
$$B=\bigcap(\sigma\cap U)\in U.$$
$B$ 不属于任何其他 $W\in\mathcal A$。若不存在其他 $W$ 则直接取 $B=\kappa$。由此 $U$ 是该同秩族中唯一包含 $B$ 的测度，因此 $U\in\mathrm{OD}_B$，其中 $B\subseteq\kappa$。这统一编码了一个高测度，但没有把分隔集合 $B$ 的秩压到 $\kappa$ 以下的有界层，因而不自动解决小参数共尾性覆盖。

### 最小弱 Mahlo 目标的另一个直接限制

如果 $\kappa$ 是 $\lambda$ 以上的第一个真实弱 Mahlo，则不可能同时是第 1 节的闭包跳点见证：令 $S$ 为 $\kappa$ 以下所有真实弱 Mahlo（有界于 $\lambda$）。若 $j[\kappa]\subseteq\kappa<j(\kappa)$，目标正确计算 $\kappa$ 弱 Mahlo，故 $\kappa\in j(S)$；任取 $\kappa$ 中普通 club $C$，有 $\kappa\in j(C)$，反射就使 $S$ 平稳，矛盾。这个论证不需要第 11 节最小闭包跳点的固定点集合。它再次说明要求存在条件 A 的反证目标比原问题的首个见证强。


## 21. 为什么不能从单一秩伯克利普遍要求更高秩伯克利或强不可达

公开 [Q52Alternative](https://github.com/Infinilux/goldberg-q5-1/blob/cdf8d271b4f5308f6e77264c2049ef958e931b8a/Goldberg/Q52Alternative.lean) 的条件性证明是正确方向：若给定 $\lambda$ 上还有更高秩伯克利基数，则从高临界点得到 $\lambda$ 以上弱 Mahlo。下面给出其适用范围的一个相对一致性边界。

本节称一个不可数基数 $\delta$ **强不可达**，若对每个 $a<\delta$，没有从 $V_a$ 到 $\delta$ 的共尾函数。如果这种 $\delta$ 存在，则 $V_\delta$ 满足 ZF：替换公理可直接核查，对 $V_\delta$ 中的集合及内部唯一值关系，在外部用替换形成值集；若值的秩共尾于 $\delta$，将定义域包含进某个 $V_a$ 后补默认值就得到被禁止的共尾函数。因此值集的秩有界于 $\delta$，实际在 $V_\delta$ 内。其他 ZF 公理对这种极限秩段如常核实，不用选择公理。

若 $j:V_\beta\to V_{\beta'}$ 是足够高的真实初等嵌入，且临界点为 $c$，则 $c$ 是上述意义的强不可达。由秩归纳 $j$ 固定 $V_c$ 中每个点（域和像秩段一致，成员关系排除额外点）。若 $f:V_a\to c$ 共尾，$a<c$，则 $j(f)$ 的定义域及每项值均固定，却被初等性要求共尾于 $j(c)>c$，矛盾。特别地，若有 $\lambda$ 上的秩伯克利基数 $\mu$，其定义允许取 $\lambda<c<\mu$ 的这种临界点，所以必有 $\lambda$ 以上的强不可达基数。

记 $T=\mathrm{ZF}+\mathrm{RB}(\lambda)$（将指定的 $\lambda$ 编入理论的句子或常元）。有下列相对一致性事实：
$$\operatorname{Con}(T)\ \Longrightarrow\
\operatorname{Con}(T+\text{“}\lambda\text{ 以上无强不可达基数”}).$$
论证：给定 $T$ 的任意模型，若内部已无 $\lambda$ 以上强不可达，直接取该模型；否则取内部的最小强不可达 $\delta>\lambda$，下截到其 $V_\delta$。上段保证该秩段满足 ZF。秩伯克利性质向下保留：对其内部每个 $\lambda\le\beta<\delta$ 的目标秩段，原模型提供的初等自嵌入图及集合结构满足关系都在 $\beta$ 以上固定有限秩内，属于 $V_\delta$；初等性及其他条件绝对。并且对于 $\kappa<\delta$，是否存在 $a<\kappa$ 的共尾函数 $V_a\to\kappa$，其所有见证都属于 $V_\delta$。因此 $\delta$ 以下的强不可达性正确计算，下截模型中没有新的 $\lambda$ 以上强不可达基数。此为通常模型论相对一致性论证；不假定原模型在外部是良基或传递（若原模型确为传递，下截也确为传递）。

由前一段立即有
$$\boxed{\operatorname{Con}(T)\ \Longrightarrow\
\operatorname{Con}(T+\text{“}\lambda\text{ 是最后一个秩伯克利基数”}).}$$
在相容的背景下，不能普遍从 $T$ 推出更高秩伯克利；公开的这个充分条件有真正无法覆盖的模型情形。同样，下截模型中 $\lambda$ 以上不存在真实正规的 almost-supercompact 基数（后者的真闭性加正则性导致强不可达），但仍满足 Goldberg 的高奇异基数后继可测结果。这明确解释为何以「造一个高真强不可达/高正规 ASC」代替弱 Mahlo，原则上可能强过原题。

**不等于 Q5.2 的否定。** 弱 Mahlo 只要求低正则**平稳**，在 ZF 中并不自动要求所有低 $V_a$ 到该基数的函数有界。故无高强不可达、或 $\lambda$ 是最后的秩伯克利基数，与 Q5.2 是否有解仍有距离。若未来证明 $\lambda$ 上面第一个弱 Mahlo 在真实下截意义下必强不可达，则相同截取论证会排除其作为 $T$ 的普遍结论；这里没有证明这项额外性质。


## 22. 奇异真闭基数处的一层幂集突变：内部能够全 Łoś，但下一层不能

在第 7 节取充分高的真闭奇异 $\mu$ 和真实可测后继 $\delta=\mu^+$，及第 4 节高良基正规 $\delta$-测度 $U$。令 $N=N_\mu=\mathrm{HOD}(V_\mu)$，沿用第 20 节的有界秩参数内模型。

对每个 $\zeta<\mu$，真闭性给出 $\aleph(\mathcal P(V_\zeta\times\lambda))<\mu$（$\mu>\lambda$，把有限元组编码入某个低于 $\mu$ 的秩层，再用真 Lindenbaum 闭性）。故第 20 节对 $D_\zeta$ 的实点识别条件均在 $U$ 中成立。由 $\mu<\delta$ 的完备性取全部 $\zeta<\mu$ 项交，用一次真实点同时确定各层分隔集的成员型。$N_\mu$ 的轨迹区别总在某一 $\zeta<\mu$ 的层中出现，所以相同唯一识别论证给出
$$t=U\cap N_\mu\in N_\mu.$$
不需要假定整个 $\mathcal P(V_\mu\times\lambda)$ 有小 Hartogs 数。

### N 中的完整 Łoś

以下详细说明这一内模型中的 Łoś 并非偷用选择公理。$N$ 是可用序数 $\mu$ 定义的传递类，内含 $V_\mu$ 与所有序数。其元素是遗传可由有限个 $V_\mu$ 参数及序数参数唯一指定的集合。有限低参元组可以打包成单个低参 $p\in V_\mu$。用「某真实秩段中的有限公式号和有限序数元组」为标准序数定义码，这些码有规范良序（每个初段为集合），适当使用反射定理与集合满足关系，避免全类真值谓词。若由已在 $N$ 的输入、$\mu$ 定义集合且其所有元素均在 $N$，代入输入的低参定义可证该集合属于 $N$。尤其幂集采用 $\mathcal P(a)\cap N$，替换对具体公式限制所有量词到 $N$ 在 $V$ 中应用，其余 ZF 公理同理核查。未假定 $N$ 满足 AC。

对于任意固定公式 $\varphi$ 及 $\delta$ 域上的 $N$ 函数 $f_i$，设
$$A=\{\alpha<\delta:N\models\exists y\;\varphi(y,f_1(\alpha),\ldots)\}\in t.$$
对每一个 $\alpha\in A$ 取最小参数层 $\theta_\alpha<\mu$，使某 $p\in V_{\theta_\alpha}$ 与合法序数定义码唯一解出真实的 $N$ 内见证；再取该层内最小合法定义码。这里只取规范最小序数/代码，不逐一选择参数 $p$ 或实际见证。由 $\delta$-完备的 $U$ 及 $\mu<\delta$，参数层可以在某个 $U$-大集上固定为 $\theta<\mu$。对每个 $p\in V_\theta$，将该大集内 $p$ 对应该点最小代码确能唯一解出有效见证的点组为一纤维。所有这些纤维覆盖大集，而 $U$ 对 $V_\theta$ 索引交封闭（真闭性、Goldberg 3.5）。故存在一个固定的 $p_*$，其纤维 $U$-大。

在此纤维上按已经确定的码解出唯一见证，其余点补 $\varnothing$，得到函数 $g$。整体函数可由 $p_*$、既有各 $f_i$ 的低秩参数及序数参数经上述确定规则定义，且所有值均属于 $N$，因此 $g\in N$。这恰为给定存在公式的 Łoś 选见证步骤；其他逻辑连接词按超滤子性质归纳。由于 $N$ 中的真值集合属于 $N$，$t$ 的判断与真实 $U$ 一致。于是全 Łoś 在该**内模型的真超积**中成立。

### 内超积为良基传递类，且有真临界点 $\delta$（内模型中）

用 $N$ 内的 $t$ 构造通常 Scott 超积。它是 set-like 的：对于任意类 $[f]_t$ 的每个成员类，可以取代表 $g$ 并在 $g(i)\notin f(i)$ 的点改为 $\varnothing$；其所有值秩由一个 $N$ 内序数（如 $\sup_i\operatorname{rank}(f(i))+2$）统一界住，所以所有成员类属于一个 $N$ 内集合。有限递归形成其全前驱闭包。该闭包的全部 Scott 代表是一个真实集合，取这些代表函数的值秩的统一序数界。映射到由真实 $U$ 得到的相应序数值函数良序商，成员关系严格降低值秩的等价类。由于 $U$ 已真良基，任意真实非空子集都有关系极小元；这不依赖于把「没有可数下降链」换成 DC。该良基性向下在 $N$ 中成立，再由 Łoś 给出外延性，$N$ 中对 set-like 良基类逐个前驱闭包作 Mostowski 坍缩，得到可定义传递类 $M\subseteq N$ 和真实逐式初等的
$$j_t:N\longrightarrow M.$$

对 $\eta<\delta$，$\eta$ 值的所有实际 $N$ 函数因 $U$ 的 $\delta$-完备性皆等价于常值函数。对恒等种子的前驱，正规性又使任一压低函数等价于低于 $\delta$ 的常值，故塌缩后 $[\mathrm{id}]_t=\delta<j_t(\delta)$，且临界点为 $\delta$。因为 $M\subseteq N$，真秩归纳说明 $j_t$ 固定 $V_\delta^N$ 的每个元素：像中低秩的额外元素也是 $N$ 元素、此前已固定，换回成员关系即可。若在 $N$ 中有 $V_a^N\to\delta$ 共尾函数（$a<\delta$），取像后定义域及各值逐点不变，却应共尾于更大的 $j_t(\delta)$，矛盾。故 $\delta$ 在 $N_\mu$ 中确实是强不可达。类似地用 $\delta$ 种子及 Łoś 得 $\delta$ 在 $N_\mu$ 中弱 Mahlo（$M\subseteq V$ 仍将真实正则 $\delta$ 判为正则；内 club 的逐点像共尾于种子）。$N_\mu$ 包含全部 $V_\mu^V$，而不只是单参数的通常 ZFC 内模型。

### 只增加一层低秩参数，真实后继性质就被识别

令 $N_{\mu+1}=\mathrm{HOD}(V_{\mu+1})$。其含全部 $x\subseteq\mu$。对每个固定 $\alpha<\mu^+$，任意 $\alpha$ 上的序数关系可逐点取一个 $\mu$ 内子集的标号，编码其良序及关系为一个真实 $x\subseteq\mu$；使用序数参数和坍缩，$N_{\mu+1}$ 包含这一个原关系。有限多个序数域也可同样编码（最大域仍小于 $\mu^+$）。这里没有同时选整个 $\alpha$ 族的编码。故 $N_{\mu+1}$ 与 $V$ 对每个 $\alpha<\delta$ 的子集、较短共尾函数及基数性完全一致，$\delta$ 在 $N_{\mu+1}$ 依然是 $\mu$ 的实际后继。

因此出现精确的一层参数突变：
$$
\begin{array}{ll}
N_\mu: & \delta\text{ 强不可达，存在真实的正规测度内部 Łoś；}\\
N_{\mu+1}: & \delta=\mu^+\text{ 的后继性质及其下共尾函数逐点可读取，却不能统一择取。}
\end{array}
$$
在真实 $U$ 集中的 $S^\delta_\rho$ 上，每个 $\alpha$ 在后一模型内都有短共尾列；但任何在大集上统一选择这些列的函数都被第 3 节排除。因此关于原测度的后一模型超积，不可能同时拥有与 $U$ 的这些真实决定一致的全存在式 Łoś（不论测度轨迹是否在后一模型中）。这不是一般内模型指标层次平滑延伸；它解释了即使得到任意高这类内模型 Mahlo，也不可以取越来越高参数层的并而自动保留同一个见证。

**精确不可提升。** 若 $U$ 集中于真实 $S_\rho^\delta$，该集合属于普通 HOD, 因而属于 $N_\mu$。有 $\delta\in j_t(S_\rho^\delta)$。凡是一个足够高真秩初等嵌入在 $S_\rho^\delta,\rho,\delta$ 上与 $j_t$ 同意，并且两端正确计算共尾性，由初等性将这个集合送到真实 $S_\rho^{j_t(\delta)}$（$j_t$ 固定 $\rho<\delta$），但 $\delta$ 真正规且大于 $\rho$，矛盾。故保留这三个参数的直接提升已经严格不可能，不能拿上述完整内 Łoś 当作原题的真实 $V$ 级见证。


## 23. 反面方向的新工具：树 Prikry 强迫保留秩伯克利基数

**纸面条件定理（不是 Lean 验证，也不是 Q5.2 的反例）。** 在 ZF 中令 $\lambda$ 为最小秩伯克利基数。设 $\delta>\lambda$ 是真实正则基数，存在 $\delta$ 上延拓普通 club 滤子、集中于固定真实无限正则共尾数层 $S_\rho^\delta$ 的超滤子 $U$。则单次树 Prikry 强迫可令 $\operatorname{cf}(\delta)=\omega$，且同一 $\lambda$ 在扩张中依旧是秩伯克利基数。这里不要求 $U$ 正规，更不假设 $\delta$ 弱 Mahlo；若原来 $\delta$ 弱 Mahlo，这次强迫确实消去这个见证。保留证明本身不需要强迫的 Prikry 性质或不加有界子集定理。

### 选原嵌入及其不动超滤子

给定扩张中待处理的秩高度 $\beta>\lambda$ 和临界点下界 $\gamma<\lambda$，在地面模型选足够高的秩段自嵌入 $j:V_H\to V_H$，使 $\gamma<\operatorname{crit}(j)<\lambda$ 且固定 $\lambda,\delta,\rho,\beta$；采用第 12 节的有限序数参数固定方法，取秩段足够大以容纳以下强迫、名称表及绝对的有限公式真值表。可以用更高的 $\beta$ 做完再限制到所需秩段。令
$$D=\{\xi<\delta:j(\xi)=\xi\}.$$
第 12 节的共尾数层与闭包点论证给出 $D\in U\cap j(U)$ 及 $j(U)=U$。于是树强迫 $\mathbb P=\mathbb P(U)$ 也固定。

具体约定条件 $(t,T)$ 为有限递增 stem $t$，及该 stem 之后的树 $T$，每个节点的直接后继集合均属 $U$；序为延伸 stem 并缩树。对任意条件，在其所有未来后继处与 $D$ 取交可直接缩为合法条件。所有这些修剪是由集合递归定义的，不调用选择公理。泛型的 stem 并形成 $\omega$ 长的序列；对每个 $\xi<\delta$，有密集集要求某个 stem 点大于 $\xi$（$U$ 延拓 club，故所有尾段都属 $U$）。该序列共尾于 $\delta$。

### 在一个等价的泛型扩张里做真正的提升

令 $p=(\varnothing,D^{<\omega}_{\rm inc})$（后者指 $D$ 中所有有限递增序列）。如果泛型 $G'$ 包含 $p$，其整个分支 $s$ 逐点固定。对于 $(t,T)\in G'$，$t$ 也是固定的；每个沿 $s$ 的有限延伸在 $T$ 中，故在 $j(T)$ 中。因此 $j(t,T)$ 与 $G'$ 的每个条件相容：两 stem 是同一分支的前缀，取较长者为 stem，并在其下逐点相交两棵合法树；后继集仍属 $U$。由泛型遇到判断与该条件相容与否的密集集，$j(t,T)\in G'$。故 $j[G']\subseteq G'$。

这并不只处理某个特殊扩张。对任意原泛型 $G$，取一个其中的条件 $q=(t,T)$，其未来所有节点均在 $D$（上述修剪条件稠密）。删除有限 stem $t$，保留同一棵后继树，得到 $q'=(\varnothing,T)$；它在 $p$ 以下。两个条件以下的强迫锥由替换 stem 给出地面模型内的顺序同构，保持后继大的要求及子树序。由锥同构把 $G\upharpoonright q$ 送到 $q'$ 以下泛型，向上闭包为 $G'$，且 $V[G]=V[G']$。这个有限 stem 替换消除了必须同时固定有限初始例外点的困难。它仅用于同一扩张中的存在性证明，并未声称同一个 $j$ 提升到原来的 $G$。

### 实际扩张秩段中的名称提升

为了避免把一个高秩段暗中当作 ZF 模型，在地面构造规范集合名称层次 $N_0=\varnothing$、$N_{\alpha+1}=\mathcal P(N_\alpha\times\mathbb P)$、$N_\nu=\bigcup_{\alpha<\nu}N_\alpha$（极限）。常规估值递归及强迫定理说明，$N_\alpha$ 的估值恰遍历扩张的 $V_\alpha$。反向步骤不需从一族候选名中择取：对一个已有的集合名称，将所有较低层规范名称和强迫其属于该集合的条件一起纳入新名称。固定 $\beta$ 后，连同 $\mathbb P$ 的正则开代数一起，构造所有有限一阶公式关于结构 $V_\beta$、变量取自 $N_\beta$ 的布尔真值表。量词的布尔加和只遍历这个集合；原子真值由名称递归定义，均有足够高秩的真实集合表。选 $H$ 高过这些集合及验证递归所用的有限秩余量，故表、递归关系及其唯一性在 $V_H$ 绝对。$j$ 固定规范名称层及真值表（作为集合对象，非逐点固定），并保持其索引/值的对应关系。

定义
$$k:V_\beta^{V[G']}\longrightarrow V_\beta^{V[G']},\qquad
k(\tau^{G'})=j(\tau)^{G'}\quad(\tau\in N_\beta).$$
若两个名称估值相等，从 $G'$ 中取一个强迫相等的条件；其像仍在 $G'$，真值表的保持给出像名估值相等。故定义良好。任一公式成立时同理使用强迫其成立的条件；对否定式也同理，给出真正逐式初等性。规范的地面序数 check 名由递归定义且与 $j$ 交换，故 $k$ 在 $\beta$ 以下序数上与 $j$ 同意，尤其同样有 $\gamma<\operatorname{crit}(k)<\lambda$ 且固定 $\lambda$。这个 $k$ 是扩张中的实际集合函数，而非对地面名称的外部类操作。

最后，$\lambda$ 仍为基数：若扩张中有 $\alpha<\lambda$ 的满射到 $\lambda$，取高度高过该函数和 $\lambda$，令 $k$ 的临界点 $c>\alpha$。像函数定义域不变，每个值都是原值的 $k$ 像，故其值域不含 $c$（序数严格单调且 $c$ 是首个移动点）；初等性却要求满射到固定的 $\lambda$，矛盾。任意 $\beta,\gamma$ 均可执行上述构造，故同一 $\lambda$ 仍满足秩 Berkeley 定义。

### 对 Q5.2 的意义及限制

一次强迫只保证去掉一个指定的真实正则目标。任意集合强迫都不会把地面模型的非弱 Mahlo 序数变成弱 Mahlo：旧的非基数双射证据、短共尾列及避开真实正则基数的旧 club，全部仍有效；扩张中的真实正则基数是地面真实正则基数的子类。因此若地面模型只有有限个高弱 Mahlo，且在每次强迫后尚存的目标仍具备使本定理适用的超滤子，可有限次重复，得到保留秩伯克利而无更高弱 Mahlo 的模型。这里尤须验证覆盖所有目标和后续测度存在，不能将此假设换成“只有一个秩伯克利”。

目前尚未从单一 $\lambda$ 的存在导出这样的地面模型，也未说明如何安全处理长度至少 $\lambda$ 的目标族，更未处理低于测度存在阈值的弱 Mahlo。若某个保持目标索引族的地面自嵌入把真实正则 $\delta$ 送到较大的真实正则 $j(\delta)$，则直接提升通常受阻：在同步赋予共尾 $\omega$ 序列的构造中，目标泛型在 $j(\delta)$ 的序列若逐项是源序列的像，所有值处于 $j[\delta]$ 内，而该集合在正则 $j(\delta)$ 中有界，无法共尾。长度至少 $\lambda$ 的固定目标族的增加枚举必被临界点移动。这排除的是指定的直接同步提升方法，不排除其他强迫或其他保留秩伯克利的论证。

**现阶段结论：** 这是从单点测度走向相对一致性反例的新保留工具，非对 Q5.2 的决定。正向证明也没有被排除。


## 24. 联合树强迫与低层反射：为什么反面路线不能消去首个见证

本节记录第 23 节的精确推广及其更重要的适用范围障碍。以下均为纸面论证。

### 联合消去小目标族

设 $\lambda$ 最小 rank Berkeley，$\eta>\lambda$ 为 almost supercompact。令 $h=\sup_{\alpha<\eta}\operatorname{Hartogs}(\mathcal P(V_\alpha))$，再取 almost supercompact $\epsilon>\max(h,\eta)$。设 $T=\{\delta_i:i<\tau\}$ 是严格递增的真实正则目标序列，$0<\tau<\lambda$；假设 $T$ 由固定的序数参数在足够高秩段绝对确定，且每个 $\delta_i$ 已有 $\epsilon$-完备、延拓普通 club 并集中 $S^{\delta_i}_\omega$ 的超滤子。后一假设在足够高处可用高完备滤子延拓及原子性结果处理，而不能自动套在低处。

首先把这些候选超滤子通过集中在 $\delta_i$ 的方式统一注入某一个大序数 $\Omega>\sup T$ 上的 $\epsilon$-完备超滤子集。由 Goldberg [Lemma 3.6](https://arxiv.org/pdf/2106.05916v3#page=13) 的统一良序，在其适用的 fine 源下任选一次良序，再按每层取首个，形成全族 $(U_i)_{i<\tau}$；此步骤无需对每个 $i$ 使用选择公理。

令 $Y=\bigcup_{i<\tau}\{i\}\times\mathcal P(\delta_i)$。由同文 Proposition 2.14(1)，可取 $Y$ 的幂集上的细超滤子 $L$，集中在 Scott 秩小于 $\eta$ 的 $\sigma\subseteq Y$。在构造它的源嵌入中用 Lemma 2.7 令临界点大于 $\tau$（因为 $\tau<\lambda$）；源端的派生测度对 $\tau$ 指标的交封闭是因为该指标逐点固定，过嵌入后仍是实际 $\tau$ 指标的交封闭。可取真实极限秩段且留有有限秩余量以使这项性质绝对。类似的 fine 源用于上述统一序数 $\Omega$ 的 Lemma 3.6；取 $\Sigma_1$ 正确的高目标，并用 Lemma 3.7 得其真实良基性。

对 L-大的 $\sigma$，令 $\sigma_i=\{A:(i,A)\in\sigma\}$。有 $\operatorname{Hartogs}(\mathcal P(\sigma_i))\le h<\epsilon$，故 Lemma 3.5 保证 $\bigcap(\sigma_i\cap U_i)\in U_i$。确定性地取该交集的最小点作为 $F(\sigma)_i$；不在支持上的 $\sigma$ 则补零。由 Replacement 得 $F:\mathcal P(Y)\to X=\prod_{i<\tau}\delta_i$。推前 $W=F_*L$ 对 $\tau$ 指标交封闭，且其第 $i$ 个边际恰为 $U_i$：对 $A\in U_i$，细性使含 $(i,A)$ 的 $\sigma$ 组成大集，此时 $F(\sigma)_i\in A$。于是所有边际的大集都可同时要求。

取第 23 节的足够高秩自嵌入 $j$，这次还固定用于定义 $T$ 的有限序数参数、$\epsilon$，令 $\operatorname{crit}(j)>\tau$。$T$ 及其增枚举固定并逐点固定，因而所有 $\delta_i$ 固定。第 12 节说明每个 $U_i$ 固定，整个向量也固定（定义域逐点固定和逐值相等），$X$ 固定。设
$$D=\{x\in X:\forall i<\tau\;\; j(x_i)=x_i\}.$$
每一坐标的不动要求在 $W$ 与 $j(W)$ 中均为大集：后者有相同边际，并仍为 $\tau$ 指标交封闭。因此 $D$ 在两者中均大。$D$ 中每个元组因定义域和所有值逐点固定而固定，故对任意 $A\subseteq X$，$A\cap D=j(A)\cap D$，推出 $W=j(W)$。

在 $X$ 上作树 Prikry，要求 stem 逐坐标严格递增；对任意前一个元组，同时超过各坐标的要求在 $W$ 中（各边际延拓 club、交封闭），故为合法树。为每个 $i$ 和每个 $\xi<\delta_i$ 达到坐标 $i$ 超过 $\xi$ 是稠密的。第 23 节的有限 stem 锥同构与实际名称提升完全适用（用逐坐标递增代替单序数递增，无需 $X$ 可良序）。因此同一 $\lambda$ 保持为秩伯克利，同时每个 $\delta_i$ 成为共尾数 $\omega$ 的奇异序数。

若另有真实强不可达 $\Gamma>\lambda$，且该树强迫秩低于 $\Gamma$，则 $\Gamma$ 的强不可达性在扩张中保持：假设扩张存在 $V_a^{V[G]}\to\Gamma$ 共尾函数（$a<\Gamma$），其定义域的规范名称集 $N_a$ 与强迫条件的乘积位于某个地面 $V_b,b<\Gamma$。每个名称、条件对至多决定一个该函数的序数值；原模型强不可达性要求全部这些可能值有界，真值引理却要求它们覆盖实际函数值，矛盾。因此也可下截至 $V_\Gamma^{V[G]}$ 得 ZF+同一 RB。这个机制可删除**符合所有以上条件**的目标族，却并未证明目标族覆盖所有弱 Mahlo。

### 决定性低层障碍

**引理。** 在 ZF+RB 下，若 $\lambda$ 以上存在某个真实弱 Mahlo，则对每一个 $\eta>\lambda$ 的 almost supercompact 基数，已经有真实弱 Mahlo $\delta$ 满足 $\lambda<\delta<\eta$。

证明：取真实足够高极限秩 $V_\nu$，能绝对地断定某个 $\delta>\lambda$ 为弱 Mahlo。该性质只量化 $\delta$ 以下的基数、共尾函数及 $\delta$ 的 club，所需对象均包含在 $V_{\delta+\omega}$。在目标的存在式内明确要求这一有限秩余量。由 almost supercompact 性，以参数 $\lambda<\eta$ 固定取得初等 $\pi:V_{\bar\nu}\to V_\nu$，其中 $\bar\nu<\eta,\ \pi(\lambda)=\lambda$。在源内也有某个 $\bar\delta>\lambda$ 弱 Mahlo，且留有相同秩余量。由于源是实际秩段，所有较低共尾函数、club 及其它所需集合皆是真实存在，故 $\bar\delta$ 是真实弱 Mahlo，严格低于 $\eta$。这亦可视为 Goldberg Lemma 2.6(2) 的秩反射应用。

类似地对任何 $\tau<\eta$，若全宇宙至少有 $\tau$ 个 $\lambda$ 以上的弱 Mahlo，则固定 $\lambda,\tau$ 并反射存在一个严格增的 $\tau$ 长序列的公式，可得 $\eta$ 以下已有这么多。参数可用单个小于 $\eta$ 的序数编码；若弱 Mahlo 类无界，则其在每一个此类 $\eta$ 以下的真实序型至少是 $\eta$。

所以若 Q5.2 有肯定见证，**首个见证必在所有这些高完备测度存在阈值之下**。选更高的 $\eta$、消去更多高正则或在高强不可达处截断，并不能绕过这一最低见证。上述联合定理保留其局部意义，但“所有 $\lambda$ 以上的弱 Mahlo 都超过这一阈值”的附加条件不能从 RB 获得；在本背景中它若成立就已意味着没有弱 Mahlo。这也是为何目前转而优先研究正向的真实正则集中，而非继续扩大高尾强迫。


## 25. 正面路线：保留全部共尾数尾层的最小种子及其准确障碍

与协作者 [43d6392](https://github.com/Infinilux/goldberg-q5-1/commit/43d63927e849f2b3f9350aef3d43381ec0269aa3) 已完成的高正规测度存在定理分工，本节不重复其 Lean 形式化。研究如何让测度达到**实际**正则基数，不是 HOD 内部的计算。

### 保留共尾数尾层的最小种子

设某个真实正则 $\delta>\lambda$ 的真实正则基数集 $R=\operatorname{Reg}\cap\delta$ 无界。这个前提尚不能从前面得到的任意高正规测度存在推出，因为那些可测基数可能都是后继。若 $\delta$ 又足够高，可以定义由普通 clubs 和
$$T_\xi=\{\alpha<\delta:\operatorname{cf}^V(\alpha)>\xi\}\qquad(\xi<\delta)$$
生成的滤子。该滤子 proper：任意一个 club、有限组尾层要求，取更大的真实正则 $\rho<\delta$，该 club 与 $S^\delta_\rho$ 相交。同理，若普通 club 滤子对此前固定的高 $\eta$ 完备，则此滤子亦 $\eta$ 完备；确切地，对少于 $\eta$ 个给定滤子成员 $X_i$，定义 $\xi_i$ 为使 $X_i\cup(\delta\setminus T_{\xi_i})$ 属于普通 club 滤子的最小序数；这是唯一确定的，不需要选 club。由普通 club 滤子的完备性，所有这些集合的交仍属 club 滤子，而 $\sup_i\xi_i<\delta$；再交 $T_{\sup_i\xi_i}$ 即包含于所有 $X_i$。更稳妥的可直接使用前提是存在良基超滤子 $U$ 延拓该滤子；在有相应实际高完备性与 fine 延拓源时由 Goldberg Lemma 3.6 取得。

在真正良序的 $\delta^\delta/U$ 中，取最小等价类 $[h]$ 使 $W=h_*U$ 仍含每个 $T_\xi$。至少恒等函数合格。于是有：

* 对任何 $W$-几乎处处压低的 $g:\delta\to\delta$，$\operatorname{cf}(g(\alpha))$ 必在 $W$ 意义下有界。否则 $g\circ h$ 是更小的合格种子。
* 因为 $W$ 含全部 $T_\xi$，若 $W$ 集中在奇异点，可令 $g(\alpha)=\operatorname{cf}(\alpha)<\alpha$，其共尾数值为自身并在 $W$ 意义下无界，矛盾。因此 $R\in W$。
* 令 $L=\{\alpha\in R:R\cap\alpha\text{ 在 }\alpha\text{ 中无界}\}$。若 $L\in W$，则任何 $W$-几乎处处压低且 $W$-无界的 $f$ 可在 $L$ 上确定性地改为 $g(\alpha)=\min(R\cap(f(\alpha),\alpha))$；此函数也压低，且其共尾数是自身并 $W$-无界，矛盾。于是 $W$ 弱正规。一个一致、弱正规的超滤子含所有 clubs（若 club $C$ 的补集大，用 $\sup(C\cap\alpha)$ 得压低且无界）。由于 $R\in W$，这时确实得到 $\delta$ 弱 Mahlo。

若 $L\notin W$，令 $s(\alpha)=\sup(R\cap\alpha)<\alpha$（仅在 $R\setminus L$ 上使用）。由 $R$ 无界且 $W$ 一致，$s$ 在 $W$ 意义下也无界。如果 $s(\alpha)$ 正则在大集成立，则 $s$ 自身给出上述禁止的压低函数。因此 $s$ 在大集上奇异，而 $\operatorname{cf}(s(\alpha))$ 只能在 $W$ 意义下被某个固定 $\zeta<\delta$ 所界；否则 $g=s$ 再次违反种子极小性。若源 $U$ 还为 $\delta$-完备，则可进一步按小于 $\delta$ 的纤维压到某个固定共尾数 $\rho$。仅有 $\eta$-完备时不得这样宣称。

所以保留高共尾数的最小种子确实自动集中于真实正则，**但不自动延拓普通 club**。它准确地留下「正则积聚上确界为低共尾数奇异点之后的缺口」作为障碍。若能让所有合格种子的最小者落在 $L$，才闭合本路线。不能从集中于 $R$ 的一致测度直接得弱 Mahlo。

### 另一种最小性：最小 Ketonen 型一致测度的共尾数统一低界

固定足够高的真 almost supercompact $\eta>\lambda$，使每个真正则 $\rho\ge\eta$ 的 club 滤子有 $\eta$-完备良基延拓，且任意给定序数上的全部 $\eta$-完备超滤子可以良序，均为 Goldberg Lemmas 3.5–3.7 的 fine 源构造与真闭性后果（可取更大的已保证这些性质的共同阈值）。设 $\delta>\eta$ 真正则。取所有 $\eta$-完备良基一致超滤子中 Ketonen 最小的 $U$；该类非空，因为普通 club 滤子延拓提供见证。

为消除严格支撑定义在 $\alpha=0$ 处的约定问题，使用模测度的严格关系：$W\prec U$ 意味着存在 $A\in U$，对每个 $\alpha\in A$ 有支撑于 $\alpha$ 的良基超滤子 $W_\alpha$，且 $W=U$-lim$_{\alpha\in A}W_\alpha$。Goldberg [Lemmas 4.1–4.3](https://arxiv.org/pdf/2106.05916v3#page=17) 的证明适用于此约定。也可直接核验无选择良基性：对载体序数归纳，假定每个严格较小载体上的良基超滤子关系均有排名。对固定 $U$ 的每个前驱，用其表示族的逐点局部排名在良序的序数值函数商中取最小排名类（在测度小补集处补零）。若 $E\prec W\prec U$，将 $E$ 相对 $W$ 的表示和 $W$ 相对 $U$ 的极小排名表示作 Fubini 复合；在 $U$ 大集上，每个合成的局部超滤子都严格小于原局部超滤子，故局部排名严格下降，推得前驱排名严格下降。复合良基性由 4.1（良基序数值商的排名；无需 DC），并且复合仍严格支撑于 $\alpha$。这也证明传递性。在每个固定 $U$ 下前驱既已排名，任一非空集合取其中任一点，若该点有集合内前驱则取最低排名前驱，即得极小元。此归纳仅使用实际集合上的良基性，不把「没有可数下降链」当成 DC 的替代。

这样的 $U$ 弱正规：若压低 $f$ 在 $U$ 意义下无界，其推前仍良基、$\eta$-完备且一致，并且由点主超滤子表示严格低于 $U$，与最小性冲突。所以它确实延拓普通 club。

若 $U$ 集中于 $\{\alpha<\delta:\operatorname{cf}(\alpha)\ge\eta\}$，逐点在每个这样的 $\alpha$ 取一次到 $\alpha$ 的严格递增共尾枚举，把 $\operatorname{cf}(\alpha)$ 上一个 $\eta$-完备良基一致超滤子推前，得到支撑在 $\alpha$、在 $\alpha$ 内一致的测度。此处只为证明候选集非空，**不**对所有 $\alpha$ 选择共尾枚举。把每个候选视为 $\delta$ 上 $\eta$-完备超滤子，利用一次良序化的候选全集，按每个 $\alpha$ 取首个合适的 $W_\alpha$，直接得到全族。令 $W=U$-lim$_\alpha W_\alpha$。由 4.1 它真良基，由两次取短交它 $\eta$-完备；且对每个 $\xi<\delta$，在 $U$-多的 $\alpha>\xi$ 上 $W_\alpha$ 使 $\xi$ 以上的尾段大，因此 $W$ 一致于 $\delta$。又每个 $W_\alpha$ 支撑于 $\alpha$，故 $W\prec U$，矛盾。

所以每个这样的最小一致测度 $U$ 都集中于 $\operatorname{cf}(\alpha)<\eta$，再由 $\eta$ 完备性压到同一个固定 $\rho<\eta$ 的实际奇异共尾数层。随 $\delta$ 任意取高，这个上界 $\eta$ 不变。它并非第 4 节的任意高 $\delta$ 完备正规测度：这里极小性是在较大的 $\eta$-完备测度池中取得，不能偷偷宣称 $U$ 为 $\delta$-完备。结果说明不加约束的 Ketonen 极小化天然偏向固定阈值以下的奇异共尾数，而不自动获得真实正则集中。要达到正题必须保留其他约束（如上一小节的全部尾层）、或构造更强的局部真实反射。

**当前状态：** 正规测度存在已不是问题。最小种子能达到真实正则，却可能失去普通 club；这两项须在同一测度上成立，仍待证明。


## 26. 最小尾层种子的精确计算，以及积聚层对角化的边界

### 源正规测度时，最小种子就是正则枚举

加强第 25 节第一部分的**条件定理**。设 $\delta$ 真正则，$R=\operatorname{Reg}\cap\delta$ 无界，$U$ 是 $\delta$ 上一致、良基且真正正规的超滤子。由于 $\delta$ 正则，$R$ 的增枚举 $r:\delta\to R$ 存在并且 $r(i)\ge i$。于是 $r_*U$ 含全部共尾数尾层 $T_\xi$（因为 $r(i)$ 自身正则）。事实上
$$[r]_U=\min\{[h]_U: h_*U\text{ 含每个 }T_\xi\}.$$
若某个合格 $h$ 在 $U$-大集上满足 $h(i)<r(i)$，则其共尾数本身为更小真正则（舍去有限初段）；令 $p(i)$ 为 $\operatorname{cf}(h(i))$ 在 $r$ 中的索引。由 $\operatorname{cf}(h(i))\le h(i)<r(i)$，有 $p(i)<i$，而由全部尾层要求可知 $p$ 在 $U$ 意义下无界。与 $U$ 的真实正规性矛盾。因此最小值的精确表示成立。这一步没有假设 $U$ 已集中于正则。

若 $U$ 集中于真实奇异的固定共尾数层 $S^\delta_\rho$，则对于 $U$-几乎每个 $i$（且 $i>\rho$），$s_i=\sup_{j<i}r(j)$ 是共尾数 $\rho$ 的真实奇异序数：$r$ 严格递增，$i$ 为极限，故上确界共尾数与 $i$ 相同；同时 $s_i\ge i>\rho$。因而 $s_i<r(i)$，即上一节的缺口结构在这个特例中真实出现。更直接地，令
$$C=\{\alpha<\delta:\alpha\text{ 为极限且 }r[\alpha]\subseteq\alpha\}.$$
这是由一个具体函数生成的真实 club。若 $r(i)\in C$，则由 $r(i)\ge i$ 及闭包性必有 $r(i)=i$（否则 $i<r(i)$，将 $i$ 代入 $r[r(i)]\subseteq r(i)$ 自相矛盾）。而 $U$ 大集上的 $i$ 奇异、$r(i)$ 正则，不能相等。故最小尾层种子得到的测度 $r_*U$ **不包含这个实际 club**。相反，若原 $U$ 已集中于 $R$，恒等函数就合格，$r(i)\ge i$ 加极小性给出 $r(i)=i$ 于 $U$-大集。由此最小化尾层的直接方法甚至在假设 $\delta$ 是真正则极限并已有正规测度时，也不能把奇异集中自动修成所需的正则加 club 集中。

### 逐层无界仍未达到对角积聚点

对任一真实正规基数 $\kappa$，递归定义 $R_0^\kappa=\operatorname{Reg}\cap\kappa$，$R^\kappa_{\xi+1}=R^\kappa_\xi\cap\operatorname{Lim}(R^\kappa_\xi)$，极限取交。令 $d(\kappa)$ 意味着每个 $\xi<\kappa$ 的 $R_\xi^\kappa$ 都共尾于 $\kappa$。

假设某 $\kappa>\lambda$ 已为弱 Mahlo。则每个 $\xi<\kappa$，$R_\xi^\kappa=R_0^\kappa\cap C_\xi$，其中 $C_\xi$ 为由递归实际形成的 club：初始取全域，后继再交 $\operatorname{Lim}(R_\xi^\kappa)$，极限取已给 club 序列的交。每层平稳，故后继所取积聚点集确实 club。对这条给定序列取真实对角交
$$D=\mathop{\triangle}_{\xi<\kappa}\operatorname{Lim}(R_\xi^\kappa)\,.$$
在 ZF 中对给定 club 序列仍可按最小点递归证明 $D$ 为 club。取 $\alpha>\lambda$ 属于 $R_0^\kappa\cap D$，则 $\alpha$ 真正则、每个 $\xi<\alpha$ 的 $R_\xi^\kappa\cap\alpha$ 共尾于 $\alpha$；迭代积聚点的定义限制到 $\alpha$ 绝对，因而 $d(\alpha)$，且 $\alpha<\kappa$。

于是若弱 Mahlo 存在，令 $\delta>\lambda$ 为满足 $d$ 的最小真正则：它本身不可能弱 Mahlo（否则上段反射出更小 $d$）。虽然**所有** $\xi<\delta$ 的 $R^\delta_\xi$ 都无界，但其对角交没有 $\lambda$ 以上点：若真实正则 $\alpha>\lambda$ 属于对角交，则对每个 $\xi<\alpha$，由 $\alpha\in R_{\xi+1}^\delta$ 得 $R_\xi^\delta\cap\alpha$ 共尾，仍给出更小 $d(\alpha)$。对这些 $R_\xi^\delta$ 加上所有序数尾段生成的滤子，是 proper、$\delta$-完备的：任意不到 $\delta$ 个成员，逐个取见证包含关系的最小序数对 $(\xi,\gamma)$，再两坐标取上确界，所需 $R_\xi$ 尾段依旧无界。不用选择全族见证。任何一致延拓却都不能含这个对角交。若有高弱 Mahlo 超过当前 fine 源阈值，可按同样论证取阈值以上最小 $d$，取得高完备良基延拓，而仍不能到达对角交。

这里是逻辑上的精确边界，不是假定弱 Mahlo 存在以证明 Q5.2。即使所有积聚层都无界、甚至已进入同一个高完备测度，也还缺少真正的对角正规性。

### 固定共尾数正规测度的反射

第 16 节给出同一固定真实 $\rho$ 的任意高正规测度集中于相应的奇异层，可取位于真奇异基数的后继。该结构不只全类无界：对于足够高、超过相关良基阈值和 $\rho$ 的每个 almost supercompact $\tau$，这类测度高度在 $\tau$ 以下已经无界。给定 $\xi<\tau$，固定有限序数参数 $\rho,\xi$，取高极限秩段包含真实见证的公式（显式留出高于测度载体的有限秩余量），按 almost supercompact 性反射到低于 $\tau$ 的秩段；所有超滤子、正规性、完备性以及实际共尾数的量化在该余量下绝对，后继基数的性质也绝对。故源中已有 $\xi$ 以上的相同类型真实测度。不能同样反射全局 Ketonen 排名的极小性，除非另证源秩段正确计算它。这说明把奇异集中问题推到更高的正规测度并不会自动消失。


## 27. 迭代层的最小种子回路与共尾数 $\omega$ 的严格下降障碍

### 迭代层最小种子能够准确退回原测度

假设真正则 $\delta$ 满足第 26 节的 $d(\delta)$，且有一致、良基正规超滤子 $U$ 集中在真实奇异序数上。对 $R_0^\delta$ 中的 $\alpha$，令
$$\ell(\alpha)=\max\{\xi<\delta:\alpha\in R_\xi^\delta\}.$$
最大值存在：归纳每个 $R_\xi^\delta$ 的点均不小于 $\xi$，故层数至多 $\alpha$；极限层的交定义保证上确界本身属于那一层。补集上令 $\ell=0$。定义
$$r(i)=\min\big(R_i^\delta\setminus(i+1)\big)\quad(i<\delta).$$
存在性由每层共尾，且 $r(i)>i$。又 $\ell(r(i))=i$：若属于 $R_{i+1}^\delta$，它是第 $i$ 层的积聚点，就有严格在 $i$ 和 $r(i)$ 之间的第 $i$ 层元素，与最小性矛盾。因此 $r$ 严格递增。推前 $W=r_*U$ 含每个 $R_\xi^\delta$，因在尾部 $i\ge\xi$ 自动满足。

事实上 $[r]_U$ 是保持所有这些层的最小种子。设 $h_*U$ 同样含全部 $R_\xi^\delta$。则 $\ell(h(i))$ 在 $U$ 意义下无界，若在 $U$-大集上 $\ell(h(i))<i$ 就违反正规性。因此 $\ell(h(i))\ge i$ 在 $U$-大集上成立，此时 $h(i)\ge i$，且 $h(i)$ 真正则而原 $i$ 真奇异，故 $h(i)>i$。由定义 $h(i)\in R_i^\delta$，于是 $h(i)\ge r(i)$。所以最小种子确为 $[r]_U$。而
$$\ell_*W=(\ell\circ r)_*U=U.$$
这个精确等式说明，再把层秩本身推前，只会返回原来集中奇异层的正规测度。并且 $W$ 遗漏真实 club $\{\alpha:\alpha\text{ 极限且 }r[\alpha]\subseteq\alpha\}$，因为每个 $r(i)>i$ 自身违反该闭包条件。故在全部积聚层无界的额外条件下，最小化以保留全层、再按层数正规化的自然循环也不能闭合 Q5.2。这是特定方法的失败形状，不是 Q5.2 的反例。

### 正规 $\omega$-集中测度不能用更低的一致良基 Ketonen 测度替换

设 $U$ 是真实正规 $\delta$ 上一致良基正规测度，集中于 $\operatorname{cf}(\alpha)=\omega$。则在第 25 节的模 U 严格支撑序 $\prec$ 中，**没有任何**一致良基超滤子 $W\prec U$，即使不要求 $W$ 高完备。

否则 $W=U$-lim$_\alpha W_\alpha$，其中 $W_\alpha$ 是支撑于 $\alpha$ 的良基超滤子。如果在 $U$ 大集上 $W_\alpha$ 含某有界初段，取最小这类界 $b(\alpha)<\alpha$；由正规性压低为固定 $b$，则 $b\in W$，与一致性矛盾。故 $U$-几乎每个 $W_\alpha$ 必在 $\alpha$ 内一致。逐点取这样一个 $\alpha$ 及其一条真实 $\omega$ 共尾列，将 $W_\alpha$ 按该列的分段投影至 $\omega$，得到非主良基超滤子：一致性保证任一有限个分段的并不是大集，良基沿推前保持。但非主超滤子在 $\omega$ 上不可能良基，因为 $n\mapsto\max(n-k,0)$（$k<\omega$）的序数值等价类构成显式严格下降列。这不需要 DC，也不需要同时为所有 $\alpha$ 选择共尾列。矛盾。

一般而言，若 $U$ 集中于真实共尾数 $\rho$ 且 $\rho$ 上没有一致良基超滤子，完全同样推出其为所有一致良基超滤子中的严格极小元。因此不能指望反复在 Ketonen 顺序中下降就消除最小正规测度的 $\omega$ 奇异层；若能在某一个这样的 $U$ 下构造一致良基前驱，反倒已证明它不可能集中于该层。
