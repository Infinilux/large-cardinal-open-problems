# Sharp exponential rates for random partitions with prescribed convex-hull nerve

**Source.** Oliveros–Roldán–Soberón–Torres, *Tverberg Partition Graphs*, SIAM J. Discrete Math. 2025, [arXiv:2310.08563v1, §5](https://arxiv.org/html/2310.08563v1#S5), [DOI](https://doi.org/10.1137/23M1610938), asks what can be said about the probability of obtaining a prescribed simplicial nerve, for example a tree or cycle, in place of the full Tverberg simplex. We determine the optimal uniform exponential rate for every fixed nerve. We do not assert exact probabilities for an individual point set.

Let r,d be fixed and K a simplicial complex on all r vertices. Write m for the maximum cardinality of a face of K. Independently and uniformly color each point of an n-point set S⊂R^d with one of r labels, and let C_i be the convex hull of the points labeled i (empty if none). The event considered is that all labels occur and their convex-hull nerve is exactly K.

**Theorem.** For a constant c=c(K,d) and exponent b=b(K,d), uniformly over all S,

    Pr(nerve = K) ≤ c n^b (m/r)^n.

If K is d-representable (the nerve of r nonempty convex sets in R^d), this exponential rate is optimal: the supremum of the probability over n-point sets, even ones in general position, has n-th root tending to m/r. If K is not d-representable the event is impossible. The same rate holds for a uniform surjective labeled partition and for the unlabeled isomorphism type.

## 1. The upper bound

Consider any coloring whose nerve is K. For each minimal nonface F of K, the compact convex product A=∏_{i∈F} C_i is disjoint from the diagonal subspace of (R^d)^F. Project orthogonally to the perpendicular of the diagonal; the resulting compact convex set avoids zero. Strictly separate it from zero by a linear functional (u_i) with Σ_{i∈F}u_i=0 and Σ_{i∈F}min_{x∈C_i}u_i·x>0. Choose numbers c_i slightly below these minima such that Σ c_i>0. Thus every point with label i∈F belongs to the corresponding open halfspace u_i·x>c_i. But no x can belong to all these halfspaces for this nonface, since summing would give 0>Σ c_i>0.

For each set of certificates, at every point x∈S the labels compatible with its halfspaces contain no minimal nonface, hence form a face of K and number at most m. Each certificate therefore permits at most m^n labelings. There are only polynomially many distinct certificates on S: for one affine halfspace on n fixed points in R^d there are O_d(n^{d+1}) possible subsets by the standard hyperplane sign-pattern bound (strict membership can also be obtained by increasing the threshold slightly to avoid equality). There are a fixed number Σ_F |F| of halfspaces across all minimal nonfaces. Count the resulting patterns for certificates that satisfy the no-all-per-nonface condition; each such pattern permits ≤m^n assignments. Hence the number of desired labelings is bounded by the stated polynomial times m^n, out of r^n equally likely labelings. When K is a simplex there are no nonfaces and the bound is trivial with m=r.

## 2. The matching lower exponential rate

Assume K is d-representable. For each nonempty face F of K choose a point w_F in the intersection of its representing convex sets. Replace each representing set by the convex hull of the finitely many witnesses belonging to it. This is a compact convex representation of exactly K: every desired intersection has its witness and no new intersection is introduced by shrinking. Every minimal nonface product is at positive distance from its diagonal; thus sufficiently small thickenings of all the convex sets preserve nonfaces.

Within the thickenings choose finite polytopes for each label containing all its witnesses in their ordinary interiors (for example take the convex hull of tiny polytopal neighborhoods around each witness). The nerve is still exactly K. The vertex point sets can be chosen disjoint and in general position by a sufficiently small perturbation, because all the finitely many desired intersections now have common interior balls and all forbidden intersections have strictly positive separation. Call these fixed colored finite sets the scaffold, of total size N.

Choose a face F_0 with |F_0|=m; a small open ball is inside all its scaffold hulls. Place n−N further distinct points inside that ball in general position relative to the scaffold and each other. Independently choose each additional point's label from F_0. No convex hull is altered by these additions, so every one of the m^{n−N} colorings has nerve K. Hence the maximum probability is at least m^{n−N}/r^n, attaining the exponential rate m/r. This lower bound also works in strong general position whenever interpreted via generic finite perturbations within the open constraints.

If we condition on surjectivity, the total number of labelings in the denominator becomes r^n−O_r((r−1)^n), which has the same exponential rate (and r=1 is immediate). To count the unlabeled nerve isomorphism type rather than a fixed labeling, multiply by at most r!, likewise harmless. This completes the result.

## 3. Examples and coverage

For a tree on r≥2 vertices or a simplicial cycle on r≥3 vertices regarded as a one-dimensional complex, m=2. Each cycle is realized by the edges of a convex polygon, and every finite tree is realized as a nerve of disks in the plane by adding leaves one at a time: attach a sufficiently small disk overlapping a reserved exposed boundary arc of its parent disk while avoiding all others, and reserve exposed arcs for future children. Equivalently shrink the construction successively around existing exposed points, using finiteness. Thus in d≥2 the uniform sharp worst-case exponential rate for these examples is 2/r. For the edgeless K the rate is 1/r, and the earlier polynomial counting of crossing-free partitions fits the upper bound. For the full simplex the rate is 1, consistent with the source's high-probability Tverberg theorem.

This resolves the explicit probability direction at the level of optimal uniform exponential asymptotics for all nerves and dimensions. It does not resolve exact realization thresholds, individual-configuration probabilities, or the source's other Tverberg graph conjectures.

## Source and prior literature

The source's §5 names trees and cycles and asks this probability question; the published 2025 SIAM article retains the accessible 2023 arXiv version. Related prior work includes Alon–Onn's separable-partition counts for edgeless nerves, classical Tverberg tolerance, and the general d-Tverberg representability work cited by the source. Searches of the paper ID, authors, title, nerve probabilities, and actual WRS/TR/Transoperability/Omega/IIS/Luminary indexes found no directly matching general sharp rate. We credit the prior counting/separation methods; external review is pending.
