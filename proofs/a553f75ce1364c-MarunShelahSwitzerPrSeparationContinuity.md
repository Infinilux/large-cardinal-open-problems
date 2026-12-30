# Closed separation and low-cofinality continuity for the Cohen trace-cover principle

**Status:** complete paper proof of the stated results, pending independent review.

**Results.** We answer Marun–Shelah–Switzer's Question 4.9 affirmatively, relative just to $\mathrm{Con}(\mathrm{ZFC})$: the same first three parameters can give $\mathsf{Pr}$ at one cardinal and fail at a larger one. More strongly, after $2^\sigma>\theta$, the failure can be forced by a forcing adding no subsets of any prescribed bounded cardinal range, while preserving any positive instances in that range. We also prove in ZFC that the specific incompactness pattern proposed in Question 4.10 is impossible, and more generally prove continuity at every limit $\lambda$ of cofinality at most $\mu$. We do not settle continuity at arbitrary higher-cofinality limits.

**Source.** Pedro Marun, Saharon Shelah and Corey Bacal Switzer, [*Adding $\aleph_\omega$-many Cohen reals*](https://doi.org/10.1017/jsl.2026.10241), *Journal of Symbolic Logic*, first view 29 July 2026, [published PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/1B05840B4B95150341F2C3E47931CBBE/S0022481226102412a.pdf/adding_aleph_omega_many_cohen_reals.pdf), Definition 1.1, Lemma 3.2, Questions 4.9–4.10. The [arXiv author preprint](https://arxiv.org/abs/2511.19721) and [Shelah's Sh:1270 author copy](https://shelah.logic.at/papers/1270/) call these Definition 0.1 and Questions 3.9–3.10. The covering and trace quantifiers are the same. The negative construction below builds on the source's Lemma 4.1 matrix of Cohen subsets, but uses large supports, a two-dimensional $\Delta$-system, and one condition forcing all the differences. The source's construction with real-Cohen forcing does not give this small-power-set preservation.

## 1. Definition and two elementary permanence properties

For infinite cardinals $\sigma\le\theta<\mu<\lambda$, $\mathsf{Pr}(\sigma,\theta,\mu,\lambda)$ means there is a fixed sequence $\langle F_c:c\in[\lambda]^\sigma\rangle$ with each $F_c\subseteq\mathcal P(c)$ of size at most $\theta$, such that for every $A\subseteq\lambda$ of size $\lambda$ there is a cover $A=\bigcup_{i<\mu}B_i$ with $B_i\cap c\in F_c$ for every $i<\mu$ and $c\in[\lambda]^\sigma$. The equality implies each $B_i\subseteq A$.

In fact the definition is equivalent to requiring this for **all** $A\subseteq\lambda$. Fix an injection $e:\lambda\to\lambda$ with complement of its range of size $\lambda$. Reindex the original trace families by
$$
 F'_c=\{e^{-1}[x]:x\in F_{e[c]}\}.
$$
For any $A\subseteq\lambda$, apply the original witness to the full-sized set $e[A]\cup(\lambda\setminus e[\lambda])$ and pull each piece back under $e$. The resulting cover and its traces have the required properties. The converse is immediate. This removes the hypothesis $\lambda=\mu^+$ from the corresponding equivalence in Proposition 2.8(B); it changes the witnesses once, uniformly, not in response to $A$.

In particular, for fixed first three parameters, the principle is downward monotone in its fourth parameter. Use a witness covering all subsets, restrict to the smaller underlying set, and use its old trace families on the smaller domain. The same argument transports the principle to any set of the same cardinality by bijection.

## 2. Continuity below and at the covering cardinal

**Theorem.** Suppose $\lambda$ is a limit cardinal of cofinality at most $\mu$, and $\mathsf{Pr}(\sigma,\theta,\mu,\nu)$ holds for a cofinal set of cardinals $\nu<\lambda$ above $\mu$. Then $\mathsf{Pr}(\sigma,\theta,\mu,\lambda)$ holds.

**Proof.** Put $\tau=\operatorname{cf}(\lambda)$ and select cardinals $\langle\nu_j:j<\tau\rangle$ above $\mu$, cofinal in $\lambda$, at which the principle holds. The disjoint union of sets $X_j$ of sizes $\nu_j$ has size $\lambda$: the supremum of the sizes is $\lambda$ and $\tau\cdot\lambda=\lambda$. It is therefore enough to work on $X=\coprod_{j<\tau}X_j$. Fix witnesses $F^j$ on $X_j$ that cover **all** subsets, by section 1.

For each $c\in[X]^\sigma$ and each $j$ meeting $c$, choose in advance $d_j(c)\in[X_j]^\sigma$ with $c\cap X_j\subseteq d_j(c)$. Then set
$$
 F_c=\{\varnothing\}\cup
 \bigcup_{\{j:c\cap X_j\ne\varnothing\}}
      \{x\cap c:x\in F^j_{d_j(c)}\}.
$$
The number of blocks meeting $c$ is at most $\sigma$, so $|F_c|\le1+\sigma\cdot\theta=\theta$. For any $A\subseteq X$, successively or simultaneously cover each $A\cap X_j$ by its $\mu$ local pieces. Taken as subsets of $X$, every such piece has all its $c$-traces in $F_c$; when $c$ misses its block the trace is empty. The total number of pieces is at most $\tau\cdot\mu=\mu$. Enumerate them with padding by the empty piece if necessary. This is the asserted witness. □

In particular, all $\mathsf{Pr}(\aleph_0,\aleph_1,\aleph_2,\aleph_n)$ for $n>2$ imply $\mathsf{Pr}(\aleph_0,\aleph_1,\aleph_2,\aleph_\omega)$ in ZFC. More generally any incompactness at a limit fourth argument would have to occur at cofinality strictly above $\mu$.

## 3. A closed forcing to obtain negative instances

**Theorem.** Work in ZFC and let $\sigma\le\theta<\mu<\rho$ be infinite cardinals with $\rho$ regular and $\theta<2^\sigma$. Put $K=(2^\rho)^+$ and let $\Lambda$ be a regular cardinal with $\Lambda\ge(2^K)^+$ and $\chi^{<\rho}<\Lambda$ for every cardinal $\chi<\Lambda$. In particular one may take $\Lambda=(2^K)^+$. The forcing
$$
 \mathbb P=\operatorname{Fn}_{<\rho}(\Lambda\times K,2)
$$
of partial maps of size $<\rho$, ordered by reverse inclusion, preserves $\Lambda$ and is $<\rho$-closed. It forces $\neg\mathsf{Pr}(\sigma,\theta,\mu,\Lambda)$.

**Chain condition and the $\Delta$-system fact.** We use the following standard version, with proof for clarity. If $\Gamma>\rho$ is regular and $\chi^{<\rho}<\Gamma$ for all cardinals $\chi<\Gamma$, any $\Gamma$-indexed family of sets of size $<\rho$ has a $\Gamma$-sized $\Delta$-subsystem. Relabel their union injectively into $\Gamma$ and denote the resulting sets by $D_\delta$, $\delta<\Gamma$. On the stationary set $S^\Gamma_\rho$, each $D_\delta\cap\delta$ is bounded in $\delta$. Press down to a common bound and then thin to a stationary subset with one common value $R$ of $D_\delta\cap\delta$, using the cardinal arithmetic hypothesis. Intersect with the club of $\epsilon$ such that $D_\delta\subseteq\epsilon$ for all $\delta<\epsilon$. For any $\delta<\epsilon$ remaining, the two sets intersect in exactly $R$. This works for indexed families even if some entries repeat.

The fact applies to $K$ and $\Lambda$. For example $(2^K)^{<\rho}=2^K$ since $\rho\le K$. Applying it at $K$ to condition domains and thinning to agreement on their common root (at most $2^{<\rho}<K$ possibilities) gives the $K$-chain condition. Hence $\mathbb P$ preserves cardinality and regularity of $\Lambda$. The union of a decreasing chain of length $<\rho$ is a condition by regularity of $\rho$, proving closure and thus no new sequences of ordinals of length $<\rho$. In particular $\sigma,\theta,\theta^+$ and $\mu$ are preserved, as is the supply of $2^\sigma$ binary patterns.

**The matrix.** Write $\eta=\theta^+<\rho$. In the generic matrix $g:\Lambda\times K\to2$ let $A_\xi=\{\alpha<\Lambda:g(\alpha,\xi)=1\}$. Every $A_\xi$ is forced unbounded in $\Lambda$ by the dense requirement to put a fresh $1$ above any given bound, so it has size $\Lambda$. Suppose a condition $p_0$ forces a witness $\dot F$ for the principle. Below $p_0$ fix names $\dot B_{\xi,i}$, for $\xi<K$ and $i<\mu$, witnessing that each $A_\xi$ has the required cover with respect to this common $\dot F$.

Discard every row $\alpha$ such that $\operatorname{dom}p_0$ meets $\{\alpha\}\times K$, removing fewer than $\rho$ rows. For each remaining $\alpha$ and every $\xi<K$, put $1$ at $(\alpha,\xi)$ and strengthen to a condition $p_{\xi,\alpha}\le p_0$ deciding some $i_{\xi,\alpha}<\mu$ with
$$
 p_{\xi,\alpha}\Vdash\check\alpha\in\dot B_{\xi,i_{\xi,\alpha}}.
$$
In each row apply the $\Delta$-system fact at $K$ to these domains, thinning to agreement on the common root, and discard columns whose $(\alpha,\xi)$ lies in that root. This last step removes fewer than $\rho$ columns. Select exactly $\eta$ remaining columns $u_\alpha$. Within the selected family in row $\alpha$, all conditions agree on overlaps and each marker $(\alpha,\xi)$ is private to its own $p_{\xi,\alpha}$ among these conditions: it lies in its domain but outside the row root.

There are at most $2^K$ choices for the selected column set and its index vector $(i_{\xi,\alpha})_{\xi\in u_\alpha}$ together, since these can be coded as subsets of $K\times\mu$. Thin to $\Lambda$ rows with one fixed column set $u$ of size $\eta$ and one fixed vector $(i_\xi)_{\xi\in u}$. For each such row put
$$
 W_\alpha=\bigcup_{\xi\in u}\operatorname{dom}p_{\xi,\alpha}.
$$
The size of $W_\alpha$ is $<\rho$ by regularity and $\eta<\rho$. Apply the $\Delta$-system lemma at $\Lambda$ to get a common root $L$. Discard every row whose own markers meet $L$ (fewer than $\rho$ rows). Thin once more to have, for each fixed $\xi\in u$, identical partial maps $p_{\xi,\alpha}\restriction L$ across the remaining rows. This simultaneously costs at most $3^{|L|\cdot\eta}\le2^\rho<\Lambda$ colors. The values of the restrictions also agree across different $\xi$ whenever their domains overlap: one can check this in any single remaining row and use its same-row compatibility.

**One condition diagonalizes all the traces.** Choose a set $c$ of $\sigma$ remaining rows. Choose pairwise distinct binary patterns $h_\xi:c\to2$ for $\xi\in u$, possible because $2^\sigma\ge\eta$. Take the union of $p_0$, all $p_{\xi,\alpha}$ with $\alpha\in c$, $\xi\in u$ and $h_\xi(\alpha)=1$, and all assignments
$$
 ((\alpha,\xi),0)\quad(\alpha\in c,\ \xi\in u,\ h_\xi(\alpha)=0).
$$
All included positive conditions agree where required: within a row by its first $\Delta$-system, and between distinct rows by the common root $L$ and equality of restrictions. A new zero bit cannot conflict with a different positive condition in the same row because the marker was private in that row. It cannot conflict with another row because it lies in $W_\alpha\setminus L$ (our matched column is among $u$ whether or not its condition was included), and those petals are disjoint. Nor can it conflict with $p_0$ because we discarded all rows touched by $p_0$. There are $<\rho$ pieces and assignments, each of size $<\rho$, so this is one condition $q\le p_0$.

Every positive bit forces $\alpha\in B_{\xi,i_\xi}$ by its chosen condition. Every negative bit forces $\alpha\notin A_\xi$ and hence $\alpha\notin B_{\xi,i_\xi}$. Therefore
$$
 q\Vdash \dot B_{\xi,i_\xi}\cap\check c
       =\{\alpha\in c:h_\xi(\alpha)=1\}
 \quad\text{for all }\xi\in u .
$$
This gives $\eta>\theta$ distinct members of $\dot F_{\check c}$, a contradiction. The theorem follows. □

## 4. The consistency separation

Begin with GCH and force with $\operatorname{Add}(\omega,\omega_2)$. In the resulting model $W$, take
$$
 (\sigma,\theta,\mu,\lambda_0)=(\aleph_0,\aleph_1,\aleph_2,\aleph_3).
$$
The continuum is at least $\aleph_2$, and $\mathsf{Pr}(\sigma,\theta,\mu,\lambda_0)$ holds by the source's Lemma 3.2: the forcing is ccc and has size $\mu$, and the old $2^\sigma=\theta$. More concretely, cover any countable $c\subseteq\lambda_0$ in the extension by an old countable $d$ and allow the at most $\theta$ traces on $c$ of old subsets of $d$; any named set $A$ is the union of the old sets of points that each condition in the generic filter individually forces into $A$. There are at most $\mu$ such conditions.

Over $W$, choose $\rho>\lambda_0$ regular and apply section 3 at $\lambda_1=\Lambda$. Closure preserves $\mathcal P(\lambda_0)$ and the cardinals and sequences of length at most $\lambda_0$. Here the latter statement is about ordinal sequences; a witness trace table, which can have larger cardinality, is retained unchanged as an old set. The old table still indexes every $c\in[\lambda_0]^\sigma$ and handles every $A\subseteq\lambda_0$, since these are unchanged, and its old covers remain valid. Thus in the final model
$$
 \mathsf{Pr}(\aleph_0,\aleph_1,\aleph_2,\lambda_0)
 \quad\wedge\quad
 \neg\mathsf{Pr}(\aleph_0,\aleph_1,\aleph_2,\lambda_1).
$$
The forcing preserves both fourth-argument cardinals, although no preservation of all intermediate cardinals is asserted. This establishes the positive answer to Question 4.9. More generally section 3 preserves all positive instances with fourth argument below $\rho$ while obtaining a new negative instance above $\rho$ in the nontrivial range $\theta<2^\sigma$.

