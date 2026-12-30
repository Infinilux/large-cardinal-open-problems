# Landmark comparison by witness containment, and edge-weight stability

**Source.** Frías, Segovia-Dominguez, Chen and Gel, in Aksoy et al., *Seven open problems in applied combinatorics*, Journal of Combinatorics 14 (2023), Open Problem 1.4(ii) [journal p. 566](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2023/0014/0004/JOC-2023-0014-0004-a008.pdf#page=8), [preprint p. 8](https://arxiv.org/pdf/2303.11464#page=8). We give explicit finite conditions guaranteeing the requested homotopy equivalence, and show that the net assumption alone is insufficient. We also record the standard stability argument for part (i) with the sharp graph-size factor, crediting prior Dowker stability rather than treating (i) as an independently new general stability theorem.

Use the same finite vertex metric convention and nonnegative scale \(\alpha\). For a landmark \(l\), let
\[
 N_\alpha(l)=\{w\in W:d_G(w,l)\le\alpha\}.
\]
For any landmark set \(A\), write \(D_\alpha(A)=\mathrm{Dow}_\alpha(W,A)\). A simplex in this complex is a finite subset of \(A\) with a nonempty intersection of its \(N_\alpha(l)\)'s.

## 1. Homotopy equivalence at a fixed scale

**Witness-containment criterion.** Suppose for every \(l\in L\) there exists \(f(l)\in L'\) such that \(N_\alpha(l)\subseteq N_\alpha(f(l))\), and for every \(l'\in L'\) there exists \(g(l')\in L\) such that \(N_\alpha(l')\subseteq N_\alpha(g(l'))\). Then \(D_\alpha(L)\) and \(D_\alpha(L')\) have the same homotopy type.

Indeed, any simplex with witness \(w\) is sent by \(f\) to a simplex with the same witness, and similarly for \(g\). Both maps are simplicial. For every simplex \(\sigma\) of \(D_\alpha(L)\), its union with \(gf(\sigma)\) has the same witness as \(\sigma\). Hence \(gf\) and the identity are contiguous simplicial maps and their geometric realizations are homotopic (interpolate linearly inside the indicated simplex). The same reasoning applies to \(fg\) on \(D_\alpha(L')\). This gives actual homotopy inverse maps, not just an isomorphism of homology groups. Under the usual relation-complex convention, vertices without any witness are not faces; if the convention adds such points as isolated vertices regardless of their lack of a witness, the criterion is applied to supported vertices and one additionally requires equal numbers of these added isolated vertices. No convention issue occurs when all landmarks have witnesses.

Equivalently the criterion ensures the two complexes on the *witness* side of Dowker duality are literally identical; either proof gives the result.

**Checkable metric condition.** In particular, let \(\delta=d_H(L,L')\) be their Hausdorff distance in \(V\); for two \(\epsilon\)-nets it is at most \(\epsilon\). If
\[
 \{d_G(w,l):w\in W,\ l\in L\cup L'\}\cap(\alpha,\alpha+\delta]=\varnothing,
\]
then the criterion holds using any nearest-landmark choices across the two nets. In fact if \(w\in N_\alpha(l)\), then \(d_G(w,f(l))\le\alpha+\delta\); the gap assumption implies \(d_G(w,f(l))\le\alpha\). The other direction is identical. Alternatively, a sufficient lower-margin condition is that every distance at most \(\alpha\) be at most \(\alpha-\delta\), when \(\delta>0\). If \(\delta=0\) the two finite sets agree. One may use \(\epsilon\) in place of \(\delta\) for a more readily checkable, stronger gap. These conditions do not require \(W=V\) or that the two nets have equal cardinalities.

This establishes the requested kind of sufficient condition in Problem 1.4(ii). It does not claim a necessary and sufficient classification of all pairs of homotopy-equivalent finite complexes, which the original question does not require.

**Why one needs a condition beyond the same net radius.** Let \(G=C_6\) with unit-length edges, numbered cyclically \(0,\dots,5\), take \(W=V\) and \(\epsilon=\alpha=1\). Both \(L=\{0,3\}\) and \(L'=\{0,2,4\}\) satisfy the source's definition of a 1-net (cover and distance strictly greater than 1). The two vertices in \(L\) have no common radius-one witness, so \(D_1(L)\) is two isolated points. In \(L'\) every pair has a common witness, and none of the radius-one balls contains all three; \(D_1(L')\) is a triangle boundary. These are not homotopy equivalent, and even their first homology differs. Thus merely having the same net radius does not ensure preservation of the scale-wise homotopy type.

## 2. Weight perturbations: the sharp size factor in the standard stability estimate

Fix the same connected graph with \(n=|V|\) and two positive edge-weight functions \(\omega,\omega'\); define \(\eta=\max_{e\in E}|\omega(e)-\omega'(e)|\), with the edgeless singleton case understood as \(\eta=0\). Between any two distinct vertices choose shortest paths under both weights. Such paths can be chosen simple and hence use at most \(n-1\) edges. Evaluate a shortest path under the other weights, in each direction. This gives
\[
 \|d_G-d_{G'}\|_\infty\le(n-1)\eta.
\]
The standard Dowker relation stability estimate for fixed \(W,L\) follows immediately here from the identity inclusions
\[
 \mathrm{Dow}^{G}_r(W,L)\subseteq\mathrm{Dow}^{G'}_{r+(n-1)\eta}(W,L)
 \quad\text{and the reverse inclusion with }G,G'\text{ exchanged}.
\]
The maps compose to the corresponding shift inclusions, so algebraic stability for the finite persistence modules gives \(d_B\le(n-1)\eta\) in every dimension. This is a direct application of existing stability principles, not a new general persistence-stability theorem.

The factor \(n-1\) cannot be improved uniformly when all dimensions and all choices of \(W,L\) are permitted: take an \(n\)-vertex path with uniform weights \(a\) and increase every edge by \(\eta>0\), where \(a\ge2\eta\). Let \(W=L\) be the pair of endpoints. The two degree-zero components appear at 0; their single finite bar dies at \(d=(n-1)a\) in the first metric and \(d'=(n-1)(a+\eta)\) in the second. The cost to match the bars is \((n-1)\eta\); deleting both via the diagonal costs \(d'/2\ge(n-1)\eta\). Hence the bottleneck distance is exactly \((n-1)\eta\), for \(n\ge2\). This does not assert the same optimal coefficient if one asks only for first homology or fixed dense landmark sets.

## Source audit

The general stability and contiguity tools are classical (e.g. Chowdhury–Mémoli, [arXiv:1608.05432 / JACT 2018](https://arxiv.org/abs/1608.05432), and the later Hausdorff stability formulation in [PL Dowker](https://arxiv.org/abs/2612.03919)). We credit these general techniques. The scale-wise witness containment/gap statement and explicit failure for same-radius nets answer the stated second direction. The edge-weight estimate in part (i) and sharp zero-dimensional example are recorded separately as an application/example; we do not count (i) as another novel solution.

The original journal and preprint questions were checked. The WRS paper/answers JSON archive (13,537 papers, 19,716 answers) was queried for the source identifier, title and Dowker graph topics with no matching answer. TruReTuring's detailed public list gives a separate same-paper asynchronous-iteration answer, not these questions. Searches for the question and precise conclusions found no matching prior explicit answer to part (ii); this is a bounded source check, not a global priority claim.
