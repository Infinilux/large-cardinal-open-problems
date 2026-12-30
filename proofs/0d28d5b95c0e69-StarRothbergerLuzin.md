# A counterexample to the generalized Ψ-space star-Rothberger implication

**Source and scope.** Nur Alam and Debraj Chandra, [*Star selection principles in an uncountable setting*, arXiv:2611.40859v1](https://arxiv.org/abs/2611.40859), [Problem 4.25, PDF p. 26](https://arxiv.org/pdf/2611.40859#page=26). This answers the question of whether the displayed cardinal assumptions necessarily rule out the star-$\kappa$-Rothberger property: **no, already under GCH**, without any large-cardinal assumption. More generally we give a construction for every regular uncountable $\kappa$ satisfying $\kappa^{<\kappa}=\kappa$ and $\operatorname{in}(\kappa)=\kappa^+$. The counterexample therefore shows the proposed implication is not a theorem of ZFC (assuming ZFC is consistent). It does not assert a counterexample in every universe or for every value of $\operatorname{in}(\kappa)$.

The source's exact requirement concerns covers of cardinality $\kappa$ (the class $\mathcal O_\kappa$), not arbitrary covers of unbounded cardinality. Our proof uses that restriction.

The almost-disjoint family used below is the one already constructed in the source's Example 4.11 (pp. 20–21), reproduced with its proof for completeness. The new observation is that a single star of any $\kappa$-element open cover of this family misses at most $\kappa$ points. External review and global priority verification are pending.

## 1. Definitions

Let $\kappa$ be a regular infinite cardinal. A family $\mathcal A\subseteq[\kappa]^\kappa$ is almost disjoint when $|A\cap B|<\kappa$ for distinct $A,B\in\mathcal A$. The underlying set of the generalized Ψ-space $X=\Psi_\kappa(\mathcal A)$ is the disjoint union of $\kappa$ and a point for each member of $\mathcal A$. Isolated points are the elements of $\kappa$. A basic neighborhood of the point representing $A\in\mathcal A$ is

$$
N(A,\delta)=\{A\}\cup(A\setminus\delta),\qquad \delta<\kappa.
$$

Because $\kappa$ is regular, this is equivalent to deleting any subset of $A$ of size less than $\kappa$, as in the source's definition.

For a family $\mathcal U$ of open subsets of $X$ and $U\subseteq X$, set

$$
\operatorname{St}(U,\mathcal U)=\bigcup\{V\in\mathcal U:V\cap U\ne\varnothing\}.
$$

The space is star-$\kappa$-Rothberger in the source's sense if for every sequence $\langle\mathcal U_\xi:\xi<\kappa\rangle$ of open covers of $X$, each of cardinality exactly $\kappa$, there are $U_\xi\in\mathcal U_\xi$ such that $X=\bigcup_{\xi<\kappa}\operatorname{St}(U_\xi,\mathcal U_\xi)$.

## 2. An almost disjoint family with the requisite crossing property

**Lemma 1 (the family in Alam–Chandra's Example 4.11).** For every regular infinite $\kappa$, there is an almost disjoint family $\mathcal A=\{A_\alpha:\alpha<\kappa^+\}\subseteq[\kappa]^\kappa$ such that for every $\kappa\le\alpha<\kappa^+$ and every $\delta<\kappa$,

$$
\big|\{\beta<\alpha:A_\alpha\cap A_\beta\subseteq\delta\}\big|<\kappa.\tag{L}
$$

Here ordinal $\delta$ is identified with its set of predecessors.

*Proof.* Start with $\kappa$ pairwise disjoint sets $A_\beta\in[\kappa]^\kappa$ for $\beta<\kappa$, obtained from a partition of $\kappa$ into $\kappa$ pieces of cardinality $\kappa$. Suppose $\kappa\le\alpha<\kappa^+$ and the earlier family has been constructed. Enumerate it without repetition as $\{B_\eta:\eta<\kappa\}$. Recursively choose

$$
x_\eta\in B_\eta\setminus\left((\eta+1)\cup\bigcup_{\zeta<\eta}B_\zeta\right).
$$

The forbidden part inside $B_\eta$ has size less than $\kappa$: it is a union of fewer than $\kappa$ sets of size less than $\kappa$, because the earlier family is almost disjoint and $\kappa$ is regular. Thus each choice is possible. The choices are distinct, since $x_\zeta\in B_\zeta$ and every later choice avoids $B_\zeta$. Set $A_\alpha=\{x_\eta:\eta<\kappa\}$.

For any $\zeta<\kappa$, later choices with $\eta>\zeta$ avoid $B_\zeta$, so $A_\alpha\cap B_\zeta\subseteq\{x_\eta:\eta\le\zeta\}$ has size less than $\kappa$. This also implies that the new set is distinct from all earlier sets. Moreover, $x_\eta\in A_\alpha\cap B_\eta$ and $x_\eta>\eta$. For a fixed $\delta<\kappa$, all the $B_\eta$ with $\eta\ge\delta$ have a common point with $A_\alpha$ outside $\delta$. The exceptions are indexed by fewer than $\kappa$ ordinals. This proves (L), and transfinite recursion completes the construction. ∎

**Lemma 2 (crossing of large subfamilies).** Suppose $\mathcal A$ satisfies (L). Let $P,Q\subseteq\mathcal A$ have cardinality $\kappa^+$. For arbitrary maps $p:P\to\kappa$ and $q:Q\to\kappa$,

$$
\left(\bigcup_{A\in P}(A\setminus p(A))\right)\cap
\left(\bigcup_{B\in Q}(B\setminus q(B))\right)\ne\varnothing.\tag{1}
$$

*Proof.* Because $\kappa^+$ is regular, at least one fiber of $p$ has cardinality $\kappa^+$. Choose a subfamily $P_0$ of that fiber of size $\kappa$, and denote its constant value by $\delta$. The indices of members of $P_0$ are bounded in $\kappa^+$. Since $Q$ has size $\kappa^+$, choose $A_\alpha\in Q$ with $\alpha\ge\kappa$ greater than every index in $P_0$. Let $\varepsilon=\max(\delta,q(A_\alpha))<\kappa$. By (L) there are fewer than $\kappa$ indices $\beta<\alpha$ with $A_\alpha\cap A_\beta\subseteq\varepsilon$. As $P_0$ has size $\kappa$, choose $A_\beta\in P_0$ outside this exceptional collection. Then some $x\in A_\alpha\cap A_\beta$ satisfies $x\notin\varepsilon$. This point belongs to both unions in (1). ∎

## 3. A single star leaves only a small remainder

**Theorem 3.** The Ψ-space of every family satisfying (L) is star-$\kappa$-Rothberger for covers of cardinality $\kappa$. In fact, for every open cover $\mathcal U$ of its Ψ-space with $|\mathcal U|\le\kappa$, there is some $U\in\mathcal U$ such that

$$
|X\setminus\operatorname{St}(U,\mathcal U)|\le\kappa.\tag{2}
$$

*Proof.* For each point $A\in\mathcal A$, choose a member $U(A)\in\mathcal U$ containing that point, and choose $\delta(A)<\kappa$ with $N(A,\delta(A))\subseteq U(A)$. For each $V\in\mathcal U$ write

$$
P_V=\{A\in\mathcal A:U(A)=V\}.
$$

The nonempty $P_V$ partition the $\kappa^+$ non-isolated points into at most $\kappa$ pieces. Consequently some $P_U$ has cardinality $\kappa^+$: otherwise the union has size at most $\kappa\cdot\kappa=\kappa$. Fix such a $U$.

Let $V\in\mathcal U$ be any member with $|P_V|=\kappa^+$. By Lemma 2 applied to $P_U,P_V$ and the restrictions of $\delta$, there is a point of $\kappa$ in both

$$
\bigcup_{A\in P_U}(A\setminus\delta(A))\subseteq U
\quad\text{and}\quad
\bigcup_{B\in P_V}(B\setminus\delta(B))\subseteq V.
$$

Thus $V\cap U\ne\varnothing$, including trivially the case $V=U$. Hence every point in $P_V$ is in $V\subseteq\operatorname{St}(U,\mathcal U)$.

The non-isolated points not yet covered belong to small classes $P_V$ of size at most $\kappa$. There are at most $\kappa$ such classes, so their union has size at most $\kappa$. There are only $\kappa$ isolated points as well. This proves (2).

Given a sequence $\langle\mathcal U_\xi:\xi<\kappa\rangle$ of open covers of cardinality $\kappa$, apply (2) at $\xi=0$ and select $U_0$. Enumerate its remaining uncovered points, without repetition, by an ordinal of cardinality at most $\kappa$. Inject that remainder into $\kappa\setminus\{0\}$. At each assigned index $\xi>0$, select a member $U_\xi\in\mathcal U_\xi$ containing its assigned point, which then belongs to its own star. At unassigned indices select any nonempty member. Every point is covered by the resulting collection of stars. ∎

## 4. Application to Problem 4.25

**Corollary 4.** Suppose $\kappa$ is a regular uncountable cardinal, $\kappa^{<\kappa}=\kappa$, and $\operatorname{in}(\kappa)=\kappa^+$. There is an almost disjoint $\mathcal A\subseteq[\kappa]^\kappa$ with

$$
\lambda=|\mathcal A|=\operatorname{in}(\kappa),\qquad
\operatorname{cof}([\lambda]^\kappa,\subseteq)=\lambda,
$$

such that $\Psi_\kappa(\mathcal A)$ is star-$\kappa$-Rothberger.

*Proof.* Use Lemma 1 and Theorem 3. We have $\lambda=\kappa^+$. Every $B\in[\kappa^+]^\kappa$ is bounded in $\kappa^+$ by regularity. The family of ordinals $\{\gamma:\kappa\le\gamma<\kappa^+\}$, each regarded as a subset of $\kappa^+$ of cardinality $\kappa$, is cofinal in $([\kappa^+]^\kappa,\subseteq)$. Its size is $\kappa^+$. Conversely the union of a cofinal family must be all of $\kappa^+$ (every point lies in a $\kappa$-element subset). The union of at most $\kappa$ many sets of size $\kappa$ cannot have that size. Hence the cofinality is exactly $\kappa^+$. ∎

The assumptions in Corollary 4 are consistent with ZFC relative to ZFC. For example, in a GCH model choose $\kappa=\omega_1$. Then $\kappa^{<\kappa}=\kappa$ (by CH) and $2^\kappa=\kappa^+$. To check the remaining invariant, recall the source's definition: $\operatorname{in}(\kappa)$ is the smallest size of a family of functions $E\subseteq\kappa^\kappa$ such that every $g\in\kappa^\kappa$ is eventually different from some $f\in E$. If $|E|\le\kappa$, partition $\kappa$ into $\kappa$ disjoint subsets of cardinality $\kappa$, assign distinct pieces to distinct members of $E$, and define $g$ to agree with each $f\in E$ on its assigned piece. Each piece is unbounded in $\kappa$, so no such $f$ is eventually different from $g$. Thus $\operatorname{in}(\kappa)>\kappa$. The full family $\kappa^\kappa$ is eventually-different dominating and has cardinality $2^\kappa$, so $\operatorname{in}(\kappa)\le2^\kappa$. In GCH we obtain $\operatorname{in}(\kappa)=\kappa^+$, as required.

Consequently the answer to the necessity question in Problem 4.25 is negative. No inaccessible or weakly compact cardinal is used.

**Further distinction in the GCH example.** The constructed space is not strongly star-$\kappa$-Rothberger. Indeed $\mathfrak d_\kappa=\kappa^+$ under $2^\kappa=\kappa^+$ by the usual diagonal proof that $\mathfrak d_\kappa>\kappa$ and the trivial upper bound. The source's Theorem 4.7 says a generalized Ψ-space is strongly star-$\kappa$-Menger only when its almost disjoint family has size less than $\mathfrak d_\kappa$. Strongly star-$\kappa$-Rothberger implies strongly star-$\kappa$-Menger directly, by treating each selected point as a singleton. Therefore the counterexample also separates the star and strongly star versions, but it does not settle the different open question in Remark 4.16 asking whether the ordinary and strongly star versions coincide in full generality.

## Source and priority record

- Alam–Chandra, [arXiv:2611.40859v1](https://arxiv.org/abs/2611.40859), 30 November 2026. Definitions in §§1–2 and 4; Example 4.11 supplies the original construction; Problem 4.25 p. 26 is explicitly left open. The proof here is the crossing argument and the one-star remainder lemma, not a new almost-disjoint-family construction.
- Searched the exact arXiv ID and title, author names, Problem 4.25, star-Rothberger/generalized Ψ-space/Luzin keywords (including Hexagon, aiXiv and WRS) on 27 December 2026; also searched the project's current revision and locally downloaded WRS problem/answer indices. No prior answer to Problem 4.25 was located in those checks. This is not a guarantee that no earlier or unindexed answer exists.
- The source itself distinguishes its κ-sized-cover notion from the classical countable setting. Nothing in this note resolves Tsaban's original question about arbitrary open covers in classical Ψ-spaces.

- Hexagon public catalog searches on 27 December 2026 for `star Rothberger`, `Rothberger`, and `2611.40859` all returned zero matching works. These are search results, not an exhaustive priority guarantee. The paper proof has been independently checked by AI against the source definitions, not verified in Lean or by a human referee.
