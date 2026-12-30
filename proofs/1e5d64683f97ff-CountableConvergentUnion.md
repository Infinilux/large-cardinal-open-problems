# Exactly the countable convergent unions are class-collapse extensions

**Draft for independent review.** Companion to the [existing counterexample](../problems/set-theoretic-inevitability/paper/UncountableConvergentUnion.md); not a second count for the question after Theorem 33.

**Source.** Chris Scambler and Cesare Straffelini, [*Set-theoretic inevitability*, arXiv:2610.31040v1, §6, Definition 31 and the paragraph after Theorem 33](https://arxiv.org/html/2610.31040v1#S6). The paper's term “complete convergent chain” means a nonempty directed collection which is complete for set forcing, not necessarily a linearly ordered collection. The [author's publication page](https://cesare-straffelini.github.io/) lists the paper as accepted for *The Review of Symbolic Logic*. The companion counterexample already answers their unrestricted hypothesis negatively. The following supplies the other side of the boundary.

**Theorem.** Let $M$ be a countable transitive set model of ZFC, and let $\mathcal C$ be a nonempty complete convergent chain in the generic multiverse of set-forcing extensions of $M$, in the exact sense of Definition 31. Write $U=\bigcup\mathcal C$. The following are equivalent:

1. $U=M[G]$ for a $\operatorname{Coll}(\omega,{<}\operatorname{Ord}^{M})$-generic filter $G$ over $M$.
2. $U$ is countable in the ambient universe.
3. $\mathcal C$ has an ambiently countable cofinal subcollection for the set-forcing extension order.

In particular, the conclusion holds for every such $\mathcal C$ which is linearly ordered by inclusion. A countably generated collapse presentation can be obtained with all stages belonging to the given $\mathcal C$, not a replacement collection.

## Collapse bookkeeping

Write $\vartheta=\operatorname{Ord}^M$. Use the usual finite-support product $P$ of the individual collapses $\operatorname{Coll}(\omega,\xi)$ for $2\leq\xi<\vartheta$, where the individual conditions are finite partial functions from $\omega$ to $\xi$ ordered by extension. The first $\alpha$ coordinates form $P_\alpha$, the factor on $2\leq\xi<\alpha$. The interval factor on $\alpha\leq\xi<\beta$ is denoted $P_{[\alpha,\beta)}$, so $P_\beta$ is literally their product. Including or omitting the trivial first factors does not affect the proof. A generic for $P$ meets every dense subclass definable over $M$ with set parameters. The argument also works for the dense classes of a fixed externally countable Gödel–Bernays class part over $M$, by class-parameter Separation in the projection step below.

All set names have bounded coordinate support in $M$: take the set of conditions in the transitive closure of a set name and bound the union of their finite coordinate supports. Therefore for a $P$-generic $G$,
\[
M[G]=\bigcup_{\alpha<\vartheta}M[G\upharpoonright\alpha].
\]
In particular, $M[G]$ is externally countable since each set name is a member of $M$. This proves (1) implies (2).

## One absorption step, fixing the old filter

Suppose $g$ is $P_\alpha$-generic over $M$, $V=M[g]$, and $N\in\mathcal C$ is a set-forcing extension $V[h]$ by a nonempty $Q\in V$. We do not require $V\in\mathcal C$ for this step. Fix any $p\in P$ with $p\upharpoonright\alpha\in g$, and any height $\gamma<\vartheta$ that should be exceeded.

Choose a regular uncountable cardinal $\mu$ of $V$ larger than $|Q|^V$, $\alpha$, $\gamma$, and every coordinate in the support of $p$. Put $\beta=\mu+1$. By forcing completeness applied in $N$, some $N[c]\in\mathcal C$ is obtained using $\operatorname{Coll}(\omega,\mu)$. The finite-function collapse on the ordinal $\mu$ is the same poset in $V$ and $N$; its conditions are absolute to these transitive models. Hence $N[c]=V[h][c]$ is a $Q\times\operatorname{Coll}(\omega,\mu)$-generic extension of $V$.

In $V$, both this product and the cone
\[
P_{[\alpha,\beta)}\mathbin{\downarrow}\bigl(p\upharpoonright[\alpha,\beta)\bigr)
\]
have dense size at most $\mu$ and force $\mu$ countable. In the cone, the $\mu$ coordinate survives above any fixed finite condition (our $p$ is even supported below it); every ordinal value can still be placed at a fresh input. By the usual uniqueness of the countable collapse, these two posets are forcing equivalent in $V$. This is the absorption lemma used, for instance, by Krapf, [*Class forcing and second-order arithmetic*, Lemma 5.3.2 and its application on the following page](https://jdh.hamkins.org/wp-content/uploads/2017/01/Regula-Krapf-dissertation-Bonn-2017.pdf#page=130). Equivalently their separative Boolean completions are isomorphic, so the given extension $N[c]$ is $V[k]$ for a tail generic $k$ over $V$ containing the prescribed tail condition. All finite-function tail conditions are absolute between $M$ and $V$. The product generic $g'=g\times k$ for $P_\beta$ over $M$ has
\[
g'\upharpoonright\alpha=g,\qquad p\in g',\qquad
M[g']=N[c]\in\mathcal C,\qquad \beta>\gamma.
\]
Here $g'\upharpoonright\alpha=g$ is equality of the actual filters; it does not merely say that their extensions agree.

## Building the single generic from the countable union

Assume (2). Externally enumerate the elements $x_n$ of $U$, choose $W_n\in\mathcal C$ with $x_n\in W_n$, enumerate the dense definable subclasses $D_n$ of $P$, and fix a sequence of $\gamma_n<\vartheta$ cofinal in $\vartheta$. These choices exist in the ambient ZFC because $M$ and $U$ are countable. Begin with the trivial generic on the empty initial segment and $V=M$. Use $N=W_0$ at the first step. At subsequent steps, given $V=M[g]\in\mathcal C$, choose $N\in\mathcal C$ which is a set-forcing extension of both $V$ and $W_n$ by directedness.

For the step addressing $D_n$, the projection
\[
\{p\upharpoonright\alpha:p\in D_n\}
\]
is an element of $M$ by Separation on the set $P_\alpha$, and it is dense in $P_\alpha$: extend any condition there using density of $D_n$ in $P$, then take its restriction. Thus take $p\in D_n$ with $p\upharpoonright\alpha\in g$. Apply the absorption step to this $p$, the chosen $N$ and height $\gamma_n$. It yields a genuine extension of the current bounded generic, meeting $D_n$ and producing a bounded-stage model in $\mathcal C$ which contains $x_n$.

The union $G$ of the resulting compatible initial-segment filters is a filter on the whole $P$ since the heights are cofinal, and it meets each $D_n$. By bounded support for set names its extension is precisely the union of these bounded-stage models. Each belongs to $\mathcal C$, so $M[G]\subseteq U$, and the construction captured every $x_n$, giving $U=M[G]$.

The same sequence of bounded-stage models is cofinal in the forcing order, not merely a cover of the individual elements. If $N=M[h]\in\mathcal C$ is a set-forcing extension of $M$, its set generic $h$ belongs to $U$, and thus to some constructed bounded-stage model. That stage contains $M[h]$, and the intermediate model theorem makes it a set-forcing extension of $M[h]$. This proves (2) implies (3) as well. Conversely, a countable cofinal family covers $U$ by countably many countable set-forcing extensions of $M$, giving (3) implies (2).

Finally, suppose $\mathcal C$ is inclusion-linear. For each $\xi<\vartheta$, use forcing completeness over any fixed member to get $N_\xi\in\mathcal C$ in which $\xi$ is countable. The externally countable family $(N_\xi:\xi<\vartheta)$ must be inclusion-cofinal. Otherwise linearity gives a member containing every $N_\xi$; this member would make every ordinal below $\vartheta$ countable, which is impossible in a transitive ZFC model of height $\vartheta$. By the intermediate model theorem, inclusion between members of this multiverse automatically gives the set-forcing extension order. Apply (3).

Together with the companion perfect-family construction, this identifies external countability exactly as the missing condition. It does not contradict the first-order agreement in the source's Theorem 33, which applies whether or not the model admits a single class-generic presentation.
