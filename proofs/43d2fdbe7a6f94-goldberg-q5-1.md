# 可数子集上的 $\omega$-club 滤子原子性

本文给出 [Goldberg《Measurable cardinals and choiceless axioms》问题 5.1](https://arxiv.org/pdf/2106.05916#page=26) 的候选证明，供独立审阅。本文不主张文献优先权，也不判定 ZF 与莱茵哈特基数是否相容。

**形式化范围**　[Lean 主定理 `question_5_1`](Goldberg/Answer.lean) 已在任意 ZF 模型中从其内部秩伯克利假设推出原问题的存在性结论，同时验证所有充分大的正则基数的原子性及正则基数无界。形式化部分沿用统一 Scott 参数与共同 club 的路线，末步使用等价的代表截面反射论证，详见[英文说明](Reduction.md)。本文第 5 节的其他加强结论不在该主定理的形式化声明内。

## 命题

在 ZF 中，若存在一个秩伯克利基数，则对所有充分大的正则基数 $\delta$，在 $X=[\delta]^\omega$ 上由

$$
\{[C]^\omega\mid C\subseteq\delta\text{ 是 }\omega\text{-闭无界集}\}
$$

生成的滤子 $F$ 是原子的。换言之，每个 $F$-正集 $A$ 都包含一个 $F$-正集 $B$，使 $F\cup\{B\}$ 生成超滤子。由 [Goldberg 定理 2.20](https://arxiv.org/pdf/2106.05916#page=11)，该假设下正则基数无界。

记 $I$ 为 $F$ 的对偶理想，$Q=\mathcal P(X)/I$。两个集合在某个 $[C]^\omega$ 上一致，恰好表示它们在 $Q$ 中相等。这里使用了有限个 $\omega$-闭无界集的交仍为 $\omega$-闭无界集，这可由交替取更大最小点再取上确界得到。每个这样的集合都含有严格递增的 $\omega$ 序列，故 $F$ 为真滤子。

以下论证适用于所有可数无限子集，也适用于仅取序型为 $\omega$ 的子集。模型内部的 Lean 版本采用前一种约定。

## 1. 用标记秩段固定商

令 $\lambda$ 为最小秩伯克利基数。给定正则不可数 $\delta$，任取充分大的初始序数 $\Lambda>\delta$，令 $\rho=\Lambda+\delta+\omega$。在 $V_\rho$ 中，$\Lambda$ 是最大的初始序数，而 $\delta$ 是使 $\Lambda+\nu$ 仍为该结构内序数的最大初始序数 $\nu$。序数双射、序数和的序同构图等见证只需有限的额外秩，且 $\delta^+>\delta+\omega$。因此 $V_\rho$ 的任一初等自嵌入 $e$ 固定 $\delta$。

由 $\delta$ 正则，$C_e=\{\beta<\delta\mid e[\beta]\subseteq\beta\}$ 闭无界。在任一点之上迭代取 $e$-闭合上界 $\omega$ 次即可。$C_e$ 的共尾度 $\omega$ 点都被 $e$ 固定，因为 $e$ 把长度为 $\omega$ 的共尾列送到逐项求像的列。故 $\operatorname{Fix}(e)\cap\delta$ 是 $\omega$-闭无界的，其闭性同样来自 $e$ 在 $\omega$ 序列上的连续性。

每个 $x\in[\operatorname{Fix}(e)\cap\delta]^\omega$ 都被 $e$ 固定，因为其 $\omega$ 枚举的每一项都被固定。因此每个 $A\subseteq X$ 与 $e(A)$ 在该大集上相同，$e$ 在 $Q$ 上逐点恒等。

令 $a=\operatorname{Scott}(Q)$，即与 $Q$ 等势的所有最低秩集合所成的集合。标记秩段足够高时 $a$ 可由 $Q$ 定义且计算正确，故 $e$ 固定 $a$。对每个 $Y\in a$，任选一条双射 $b:Y\to Q$ 来论证。$e(b)$ 将 $e[Y]$ 双射到 $e[Q]=Q$，同时将 $e(Y)$ 双射到 $Q$，故 $e(Y)=e[Y]$。不需要为所有 $Y$ 同时选择双射。

**断言**　$\lambda$ 对同一 Scott 类型中的所有 $Y\in a$ 都是 $Y$-闭秩伯克利基数。否则从 $(\lambda,a)$ 定义最小坏对 $(\alpha,\gamma)$，先最小化 $\alpha$ 再最小化 $\gamma$。这里 $\alpha>\lambda$ 且 $V_\alpha$ 包含每个 $Y\in a$，$\gamma<\lambda$，但不存在临界点在 $(\gamma,\lambda)$ 且同时满足所有 $e(Y)=e[Y]$ 的 $V_\alpha$ 自嵌入。

将标记高度 $\rho$ 取到足够高，覆盖坏对以及每个基数 $\mu<\lambda$ 的最小秩伯克利失败高度。后一个集合有上界可由替换得到。$V_\rho$ 正确算出 $\lambda$ 是其最小的秩伯克利基数。对 $\beta<\rho$，$V_\beta$、嵌入图及集合满足关系均在 $V_\rho$。这里可用平坦函数图编码有限赋值和 Tarski 真值关系，使秩开销对公式长度有固定有限上界。

于是 $V_\rho$ 也算出同一个最小坏对，$e$ 固定 $\alpha$。由 $\lambda$ 的秩伯克利性，可选 $\gamma<\operatorname{crit}(e)<\lambda$。上段表明 $e$ 对所有 $Y\in a$ 满足闭合要求。限制 $e\upharpoonright V_\alpha$ 即反驳坏对。

## 2. 向下反射时让整个商落在逐点像中

用 [Goldberg 定理 2.9 及其证明中借助引理 2.11 得到的统一 Scott 秩界](https://arxiv.org/pdf/2106.05916#page=7)，取足够大的 $\theta$，使对每个上述 $Q$ 都可取 $Y\in V_\theta$ 及双射 $b:Y\to Q$，且 $\theta$ 是 $Y$-闭 almost extendible。$\theta$ 不依赖 $\delta$。另取 almost supercompact 基数 $\eta>\theta$，并从今令 $\delta>\eta$。

对 $\beta<\eta$，$V_\beta$ 不满射到 $\eta$ 或更大序数。对“$V_\beta$ 上每个预良序都有到序数的保序满射”用引理 2.6(2)，反射到同一低于 $\eta$ 的秩，预良序和塌缩的检验绝对。

固定 $A\in F^+$。取极限 $\alpha$ 足够高，且取 $\gamma<\theta$ 使 $\operatorname{rank}(Y)+\omega<\gamma$。令 $p=(\delta,A,Y,b)\in V_\alpha$。由 $Y$-闭 almost extendibility 取

$$
h:V_{\alpha+\omega}\to V_\zeta,\qquad
h(\gamma)=\gamma,\quad h(\theta)>\alpha+\omega,\quad h(Y)=h[Y].
$$

图 $h\upharpoonright Y$ 属于 $V_\gamma$。把 $h$ 应用于这张图，再用 $h(Y)=h[Y]$，得到 $h(h(Y))=h[h(Y)]$。事实上，$h(h\upharpoonright Y)$ 在 $z=h(y)$ 上取 $h(z)$。将 $h$ 应用于相应满射，便知 $h\upharpoonright V_\alpha$ 对 $V_\alpha$ 中由 $h(Y)$ 满射到的每个集合满足闭合要求。

于是 $V_\zeta$ 中，$h\upharpoonright V_\alpha$ 见证存在一个源高度小于 $h(\theta)$ 的极限秩段到 $V_{h(\alpha)}$ 的初等嵌入，固定 $\gamma$，把 $h(p)$ 放进值域，并对由 $h(Y)$ 满射到的源集合满足闭合要求。把这个存在式反射回去，得到

$$
\pi:V_{\bar\alpha}\to V_\alpha,\qquad
\bar\alpha<\theta,\quad \pi(\gamma)=\gamma,\quad p\in\operatorname{ran}(\pi),
$$

其中 $\bar\alpha$ 为极限，$\pi$ 对由 $Y$ 满射到的源集合满足闭合要求。

以横线记前像。$\pi\upharpoonright\bar Y$ 给出到 $Y$ 的单射，其图就在 $V_{\bar\alpha}$ 中，因为两边的秩都低于 $\gamma<\bar\alpha$。反演该单射并在剩余输入上取一个固定值，得到源内的满射 $Y\twoheadrightarrow\bar Y$。于是 $\pi(\bar Y)=\pi[\bar Y]$。应用 $\bar b$ 即得

$$
\pi(\bar Q)=\pi[\bar Q]=Q.
$$

两端正确计算 $X,F,I,Q$。可数枚举、幂集、等价关系、超滤子及指标集合函数都只需 $\delta$ 或 $\bar\delta$ 之上的固定有限秩，分别包含在两个极限秩段中。

## 3. 共同闭无界集给出代表截面

令 $K$ 为所有源 $\omega$-club 的 $\pi$ 像的交。该像族可注入某个 $V_\beta$，其中 $\beta<\theta$。对每个 $\xi<\delta$，在各像 club 中取超过 $\xi$ 的最小点。所有这些最小点共同有界，否则一个低秩集合满射到 $\delta$ 的共尾子集，因 $\delta$ 正则会满射到 $\delta$。取对应界函数的普通 club 闭合点。每个共尾度 $\omega$ 的这样的点都在所有像 club 中，所以 $K$ 无界。$K$ 继承 $\omega$-闭性，故是 $\omega$-club。

若 $\bar B_0,\bar B_1$ 在源中模 $\bar I$ 相同，则它们在某座源 $\omega$-club 的可数子集上一致。$K$ 包含于这座 club 的 $\pi$ 像中，故 $\pi(\bar B_0),\pi(\bar B_1)$ 在 $[K]^\omega$ 上逐点相同。由 $\pi[\bar Q]=Q$ 可定义

$$
R(q)=\{x\in[K]^\omega\mid
\exists\bar B\subseteq\bar X\
(\pi([\bar B])=q\ \land\ x\in\pi(\bar B))\}.
$$

由于上述逐点一致，$R(q)$ 等于任一对应 $\pi(\bar B)$ 在 $[K]^\omega$ 上的限制，因而确是 $q$ 的代表。这一步没有逐类选择。

## 4. 正集内的原子

取一个 $x_*\in A\cap[K]^\omega$，令

$$
\bar D=\{\bar B\subseteq\bar X\mid x_*\in\pi(\bar B)\}.
$$

$\bar D$ 是源秩段中的集合，是延拓 $\bar F$ 且含 $\bar A$ 的超滤子。若 $\bar f:\bar Q\to\bar D$，则 $x_*$ 落在每一项 $\pi(\bar f)(\pi(\bar q))$ 中。这些指标遍历 $Q$，故 $x_*\in\pi(\bigcap\operatorname{ran}(\bar f))$。因此 $\bar D$ 对 $\bar Q$ 指标交封闭。由初等性，$U=\pi(\bar D)$ 延拓 $F$，含 $A$，且对 $Q$ 指标交封闭。

令 $B_0$ 为所有属于 $U$ 的 $R(q)$ 的交，等价地，对其余指标填入 $X$。于是 $B_0\in U$。对任意 $C\in U$，有 $R([C])\in U$ 且 $B_0\subseteq R([C])$，故 $B_0\setminus C\in I$。对 $C\notin U$ 应用其补集。因此 $[B_0]$ 非零并决定每个商类，是原子。$B_0\cap A$ 属于 $U$，与 $B_0$ 模 $I$ 相同，是 $A$ 下的原子。

## 5. 同一个大集上的同时分割

向下反射时可不把 $A$ 放进参数。于是同一个 $K$ 和 $R$ 对每个 $x\in[K]^\omega$ 都可用。逐点定义 $\bar D_x=\{\bar B\subseteq\bar X\mid x\in\pi(\bar B)\}$。与上节相同，$U_x=\pi(\bar D_x)$ 对 $Q$ 指标交封闭，并且 $C\in U_x$ 当且仅当 $x\in R([C])$，用模 $I$ 等价的一个源像代表检验即可。

$R$ 在 $[K]^\omega$ 上保存布尔补和有限交，因为这可在任意有限组源像前代表上检验。所以

$$
B_x=\bigcap\{R(q)\mid x\in R(q)\}
$$

是含 $x$ 的正原子代表。它恰由与 $x$ 有同一成员模式的点组成，不同模式的代表严格不交。这就在同一个 $F$-大集 $[K]^\omega$ 上同时给出了全部原子的互斥代表。

每个原子 $q$ 都出现，因为可取任一 $x\in R(q)$，然后 $[B_x]\le q$，故相等。对任一原子子族取相应块的并，便实现包含恰好这些原子的商元。因此

$$
Q\cong\mathcal P(\operatorname{At}(Q)).
$$

## 适用范围

论证不要求莱茵哈特嵌入、依赖选择、商可良序或代表族的任意低秩指标完备性。它不直接推出反向的强着色，也不给出 $\mathrm{ZF}(j)$ 的一致性或不一致性证明。
