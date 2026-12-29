# A subgroup form of Haar-null/meager decomposition

**Status: paper proof, pending independent review.**

**Source and scope.** Márk Poór, [*Small-large subgroups of locally compact abelian Polish groups*, J. Math. Anal. Appl. 478 (2019), 345–356](https://doi.org/10.1016/j.jmaa.2019.03.018), [arXiv v3, Question 17](https://arxiv.org/pdf/1706.01164v3#page=13), asks whether non-locally compact Polish groups always have a Haar-null nonmeager subgroup and whether they always have a meager non-Haar-null subgroup. We prove that the first existence question is equivalent, group by group, to Darji's Haar-null/meager decomposition question. In particular it has a positive answer in all cases where that decomposition is known. We also give a relative positive answer to the second direction for $\mathbb Z^\omega$ under $\mathfrak b=\mathfrak c$. Neither argument decides the universal existence question for arbitrary non-locally compact Polish groups.

## A general theorem for translation-invariant ideals

**Theorem 1.** Let $G$ be a Polish group and let $\mathcal I$ be a left-translation-invariant $\sigma$-ideal on $G$ with a Borel basis. The following are equivalent.

1. Some member of $\mathcal I$ is nonmeager.
2. $\mathcal I$ contains a dense $G_\delta$ set, or equivalently $G$ is the union of a meager set and a member of $\mathcal I$.
3. $\mathcal I$ contains a dense nonmeager subgroup of $G$.

Moreover, under these conditions **every countable subset of $G$ is contained in a dense nonmeager subgroup from $\mathcal I$**.

**Proof.** If $B$ is a Borel hull in $\mathcal I$ of a nonmeager member, its Baire property gives a nonempty open $O$ in which $B$ is comeager. Countably many left translates of $O$ cover $G$ (every point is in some left translate, and $G$ is Lindelöf). The corresponding union of translates of $B$ belongs to $\mathcal I$ and is comeager: its complement intersects each of these open sets in a relatively meager set, hence is meager. A comeager set contains a dense $G_\delta$ subset. This gives (1) $\Rightarrow$ (2), and (3) $\Rightarrow$ (1) is immediate.

To prove the remaining implication with the asserted strengthening, fix a countable subgroup $D$ that is dense in $G$ and contains the prescribed countable set. Such a subgroup is obtained by adjoining a countable dense subset and taking the generated subgroup. If $C\in\mathcal I$ is a dense $G_\delta$, then $\bigcap_{d\in D} dC^{-1}$ is a dense $G_\delta$. Choose $t$ in this intersection. Then $D\subseteq tC$, and $tC$ is again in $\mathcal I$.

We prove the following purely topological statement: whenever a $G_\delta$ set $Y$ contains a countable dense subgroup $D$, it contains a nonmeager subgroup extending $D$. Write $Y=\bigcap_{n\ge1}U_n$ with $U_n$ decreasing open, and enumerate $D$ by $(d_j)_{j\ge1}$ with repetitions if necessary. For each $n\ge1$, choose an open symmetric subset $S_n$ containing $1,d_1,\ldots,d_n$ such that
$$
S_n^n\subseteq U_n.
$$
To see this, take the finite symmetric set $F_n=\{1,d_1,d_1^{-1},\ldots,d_n,d_n^{-1}\}$. Every length-$n$ product of elements of $F_n$ belongs to $D\subseteq U_n$. Continuity of multiplication at the finitely many tuples from $F_n^n$ gives open neighborhoods of all elements of $F_n$ whose union has its $n$-th power inside $U_n$; intersect that union with its inverse to make it symmetric.

Fix a free ultrafilter $\mathscr U$ on the positive integers and set
$$
H=\{x\in G:\ \text{for some }k\ge1,\quad \{n:x\in S_n^k\}\in\mathscr U\}.
$$
Symmetry and $S_n^k S_n^\ell=S_n^{k+\ell}$ give inverse and product closure by intersection in $\mathscr U$. Each $d_j$ belongs to $S_n$ for all $n\ge j$, so $D\subseteq H$. If $x\in H$ with index $k$, then for arbitrarily large $n\ge k$ we have $x\in S_n^k\subseteq S_n^n\subseteq U_n$. The decrease of the $U_n$ implies $x\in Y$.

To prove that $H$ is nonmeager, let $(W_m)_{m\ge0}$ be any sequence of dense open subsets of $G$. Construct two sequences of nested nonempty open neighborhoods, indexed by $i=0,1$, with the closure of each new neighborhood contained in the preceding one and diameters tending to zero for a fixed complete compatible metric. At stage $m$, branch $i=m\bmod2$ is active. Maintain a cutoff $N_m$ and a marked $d_j$ in the current active neighborhood such that $j\le N_m$. Initialize with any such mark in the first active neighborhood. Refine the inactive neighborhood so its closure lies in its old neighborhood and in $W_{\lfloor m/2\rfloor}$, and choose a marked $d_{j'}$ inside it. Then choose $N_{m+1}>\max\{N_m,j'\}$. Refine the active neighborhood around its mark so its closure is contained in its old neighborhood and in all the finitely many $S_n$ with $N_m\le n<N_{m+1}$; the mark belongs to all these open sets. This prepares the next stage, when the roles reverse.

Completeness gives limit points $x_0,x_1$ for the two branches. Each belongs to every $W_m$. For $n\ge N_0$, the branch active on the block containing $n$ has its limit point in $S_n$. Hence $\{n:x_0\in S_n\}\cup\{n:x_1\in S_n\}$ contains a tail, so at least one of these two index sets belongs to $\mathscr U$. Its branch point is in $H\cap\bigcap_m W_m$. Thus $H$ meets every dense $G_\delta$, which proves that it is nonmeager. Applying this statement to $Y=tC$ proves the theorem. $\square$

## Applications to Poór's question

Take $\mathcal I$ to be the ideal of Haar-null sets defined by Borel hulls and two-sided witness measures, exactly as in Question 17. It has a Borel basis, is translation invariant, and is a $\sigma$-ideal. Theorem 1 yields:
$$
\begin{array}{c}
G\text{ has a nonmeager Haar-null subgroup}\\
\Longleftrightarrow\\
G\text{ is the union of a meager set and a Haar-null set}.
\end{array}
$$
The right side is the Borel-hull form of Darji's decomposition problem. The equivalence between the Borel-hull and generalized Haar-null formulations of that decomposition is discussed in [Elekes and Nagy, *Haar null and Haar meager sets: a survey and new results*, Bull. Lond. Math. Soc. (2020), Question 5.4.1 and Remark 5.4.2](https://doi.org/10.1112/blms.12340): a comeager generalized Haar-null set contains a dense Borel $G_\delta$ with the same witness measure. Their Theorem 5.4.12 already proves the equivalence with containment of each countable set in a $G_\delta$ Haar-null set, using the translation argument. We strengthen the containing set to a nonmeager subgroup (with a Haar-null $G_\delta$ hull); we do not re-claim the known decompositions or the known countable-set containment.

In particular, the first direction of Poór's question is affirmative for every non-locally compact Polish group with a two-sided invariant metric, for $S_\infty$ and $\operatorname{Aut}(\mathbb Q,<)$, for the unitary group $\mathcal U(\ell^2)$ with the strong operator topology, and for the automorphism groups of the random graph and the countable atomless Boolean algebra. Use the decompositions credited in the survey's Theorems 5.4.4–5.4.6. The orientation-preserving homeomorphism groups of the interval, circle and closed two-dimensional disk are further applications by [Darji, Elekes, Kalina, Kiss and Vidnyánszky, *The structure of random homeomorphisms*, Israel J. Math. 237 (2020), 75–113](https://doi.org/10.1007/s11856-020-2001-4), Corollaries 6.1, 6.2 and 6.5 of the [arXiv text](https://arxiv.org/pdf/1705.01884). The result for interval homeomorphisms includes a group with no nonempty openly Haar-null set; no openly Haar-null hypothesis was needed.

## A relative positive result for the opposite direction

**Theorem 2.** If $\mathfrak b=\mathfrak c$, then $\mathbb Z^\omega$ has a dense meager subgroup that is not Haar null. Here $\mathfrak b$ is the minimum size of an eventually unbounded family in $\omega^\omega$, and $\mathfrak c=2^{\aleph_0}$.

**Proof.** Enumerate all Borel Haar-null subsets of $\mathbb Z^\omega$ as $(B_\alpha)_{\alpha<\mathfrak c}$, using repetitions if necessary. Start with the countable dense subgroup $D=\bigoplus_\omega\mathbb Z$. At stage $\alpha$, let $H_\alpha$ be generated by $D$ and the earlier choices $x_\beta$. Its cardinality is at most $\max(\aleph_0,|\alpha|)<\mathfrak b$. Thus choose $f_\alpha\in\omega^\omega$ eventually bounding $n\mapsto |h(n)|+1$ for every $h\in H_\alpha$.

The cone
$$
P_\alpha=\{x\in\mathbb Z^\omega:\ \forall n,\ x(n)>f_\alpha(n)\}
$$
contains a translate of every nonempty compact $K\subseteq\mathbb Z^\omega$: each coordinate projection of $K$ is finite, so translate it coordinatewise above the given bound. Such a cone is not Haar null, because any proposed probability witness gives positive mass to some compact set, hence to a translate of the cone. Choose $x_\alpha\in P_\alpha\setminus B_\alpha$.

Put $H=\langle D\cup\{x_\alpha:\alpha<\mathfrak c\}\rangle$. For an element of $H\setminus D$, give it a finite expression, combine repeated generator coefficients, and let $\alpha$ be its latest generator with nonzero coefficient $k$. It is $k x_\alpha+h$ for $h\in H_\alpha$, and it eventually has the strict sign of $k$ since $x_\alpha(n)>|h(n)|+1$ for all sufficiently large $n$. The sets of eventually nonnegative and eventually nonpositive integer sequences are both meager: for each fixed starting coordinate the corresponding condition is closed with empty interior, and there are only countably many starts. Thus $H$ is meager. It is dense because it contains $D$; it is not Haar null since it is not contained in any enumerated Borel Haar-null set. $\square$

Theorem 2 uses a cardinal hypothesis (in particular it applies under CH); it is not an unconditional result or a general statement about Polish groups. Theorem 1, by contrast, is unconditional and separates the new subgroup characterization from the pre-existing state of the decomposition problem.
