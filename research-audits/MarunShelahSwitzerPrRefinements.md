# Two refinements of the trace-cover separation and continuity

**Status:** complete paper proof, pending independent review. Companion to [the main note](MarunShelahSwitzerPrSeparationContinuity.md).

These refinements concern Marun–Shelah–Switzer, [*Adding $\aleph_\omega$-many Cohen reals*](https://doi.org/10.1017/jsl.2026.10241), Questions 4.9–4.10. Retain the exact definition of $\mathsf{Pr}(\sigma,\theta,\mu,\lambda)$ and the proof in *Closed separation and low-cofinality continuity for the Cohen trace-cover principle* (main note). They are refinements of those results, not additional solutions to unrelated questions.

## 1. Explicit $\aleph_3$ versus $\aleph_6$, with all cardinals preserved

Starting with GCH, force first with $\operatorname{Add}(\omega,\omega_2)$. In the resulting $W$, $\mathsf{Pr}(\aleph_0,\aleph_1,\aleph_2,\aleph_3)$ holds by Marun–Shelah–Switzer Lemma 3.2, since the ground-model $2^{\aleph_0}$ was $\aleph_1$, the forcing is ccc, and its size is $\aleph_2$. Also $W\models 2^{\aleph_0}=\aleph_2$: it adds $\aleph_2$ distinct reals, and nice names give the matching upper bound, since under GCH $(\aleph_2)^{\aleph_0}=\aleph_2$ in the initial ground model. GCH still holds at each infinite cardinal $\nu\ge\aleph_2$. Indeed with a fixed poset $\mathbb P_0$ of size $\aleph_2$, the number of nice names for subsets of $\nu$ is at most $(2^{|\mathbb P_0|})^\nu=2^\nu$ as computed in the initial ground model; the old subsets remain and ccc preserves the old cardinals.

In $W$ put $\rho=\aleph_4$, $K=\rho^+=\aleph_5$, $\Lambda=K^+=\aleph_6$, and force with $\operatorname{Fn}_{<\rho}(\Lambda\times K,2)$. We have $\rho^{<\rho}=\rho$ because $\rho=2^{\aleph_3}$, and $K^{<\rho}=K$ because $K=2^\rho$. These bounds give the generalized $\Delta$-system lemma at $K$ and $\Lambda$: for every smaller $\chi$, $\chi^{<\rho}$ is at most $\rho$, respectively at most $K$. For the first chain condition use agreement on the root, with at most $2^{<\rho}\le\rho$ possibilities, so the forcing is $\rho^+$-cc. Together with $<\rho$-closure this preserves all cardinals: the closure protects the cardinals up to $\rho$, and the chain condition protects cardinals at least $\rho^+$. In particular the first three parameters, the continuum and both fourth arguments are unchanged, and no subset of $\aleph_3$ is added.

The matrix proof of the main note works with these smaller choices. To check every counting step, $\eta=\aleph_2<\rho$. In each row the $\Delta$-system on $K$ columns can be thinned to agree on its root because $2^{<\rho}\le\rho<K$. There are
$$
 \bigl|[K]^\eta\bigr|\cdot(\aleph_2)^\eta\le K^\eta=K<\Lambda
$$
choices for the selected column set and its chosen cover-index vector, so $\Lambda$ many rows have the same values. Apply the $\Delta$-system lemma at $\Lambda$ to the row supports. Fixed-root restriction profiles cost at most $3^{|L|\cdot \eta}\le 2^\rho=K<\Lambda$. The remaining private-marker argument and simultaneous assignment in one condition therefore work unchanged. Thus the final model satisfies
$$
 \mathsf{Pr}(\aleph_0,\aleph_1,\aleph_2,\aleph_3)
 \quad\wedge\quad
 \neg\mathsf{Pr}(\aleph_0,\aleph_1,\aleph_2,\aleph_6).
$$
Both forcing steps preserve all cardinals, and this gives an explicit smaller separation; no minimality of either fourth argument is claimed.

## 2. Continuity at a cofinality that carries a sufficiently complete uniform ultrafilter

Let $\lambda$ be a limit cardinal, $\kappa=\operatorname{cf}\lambda$, and suppose $U$ is a uniform $\mu^+$-complete ultrafilter on $\kappa$. Here $\mu^+$-complete means closed under intersections of fewer than $\mu^+$ members. Assume $\mathsf{Pr}(\sigma,\theta,\mu,\lambda_j)$ for an increasing cofinal sequence $\langle\lambda_j:j<\kappa\rangle$ of cardinals above $\mu$. Then $\mathsf{Pr}(\sigma,\theta,\mu,\lambda)$ holds.

For each $j$ take a local witness $F^j$ on $\lambda_j$ handling every subset of $\lambda_j$, not just those of size $\lambda_j$; this is possible by the padding-and-pullback lemma in the main note. For a fixed $c\in[\lambda]^\sigma$, let
$$
 F_c=\{x\subseteq c:\{j<\kappa:c\subseteq\lambda_j,\ x\in F^j_c\}\in U\}.
$$
Every tail is in $U$ by uniformity. Also $\kappa>\mu$: otherwise intersecting $\kappa$ many complements of singletons in $U$ would give the empty set. Thus each $c$ is contained in $\lambda_j$ for a tail of $j$. If $F_c$ had $\theta^+$ many distinct elements, intersect their witnessing sets in $U$ (there are $\theta^+\le\mu$ of them) and choose one $j$ in the intersection. This contradicts $|F^j_c|\le\theta$.

For any $A\subseteq \lambda$, choose local covers $\langle B^j_i:i<\mu\rangle$ of $A\cap\lambda_j$ for the local witnesses. Set
$$
 B_i=\{\alpha<\lambda:\{j<\kappa:\alpha\in B^j_i\}\in U\}.
$$
Each $B_i\subseteq A$. Any $\alpha\in A$ lies in some piece on each sufficiently late stage; if none of the $\mu$ individual membership sets belonged to $U$, their $\mu$ complements would intersect in a set in $U$, disjoint from that tail. Thus the $B_i$ cover $A$. For a fixed $i,c$, for each $\alpha\in c$ use its $U$-large set of stages of membership or nonmembership according as $\alpha\in B_i$ or not. Intersect these $\sigma$ sets and the tail on which $c\subseteq\lambda_j$. On the resulting $U$-large set, $B_i\cap c=B^j_i\cap c\in F^j_c$; hence $B_i\cap c\in F_c$. This is the desired global witness.

In particular the result applies when $\operatorname{cf}\lambda$ is measurable and greater than $\mu$. It does not cover arbitrary cofinalities larger than $\mu$.

