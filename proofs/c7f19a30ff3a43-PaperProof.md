# Mutually continuous-image ultrafilters need not be homeomorphic

**Status.** Complete consistency counterexample, under CH (more generally, existence of a selective ultrafilter), to the specific mutual-continuous-image/homeomorphism implication in Problem 47 of Hart and van Mill. The maps are continuous on the entire ambient Cantor spaces and are surjective even there. The resulting ultrafilter subspaces are not homeomorphic at all, hence not related by an ambient homeomorphism. This does not claim that ZFC alone always produces a counterexample.

**Source.** K. P. Hart and J. van Mill, *Problems on \(\beta\mathbb N\)*, Topology and its Applications 364 (2025), 109092, [DOI:10.1016/j.topol.2024.109092](https://doi.org/10.1016/j.topol.2024.109092), [published PDF pp. 14–15, Problem 47](https://pure.tudelft.nl/ws/portalfiles/portal/240511565/1-s2.0-S0166864124002773-main.pdf#page=16); see also [arXiv:2205.11204](https://arxiv.org/abs/2205.11204). The authors define \(p\le_c q\) if there is a continuous function \(h:2^\omega\to2^\omega\) with \(h[q]=p\), treating ultrafilters as spaces of characteristic functions. They ask whether \(p\le_c q\) and \(q\le_c p\) imply the existence of a homeomorphism of \(2^\omega\) taking \(p\) onto \(q\). We answer this precise subquestion, not the other general classification questions in Problem 47.

## 1. A selective ultrafilter and two countable ground sets

For a countable set \(I\) write \(2^I\) for its Cantor space, identifying points with subsets of \(I\). Given a free selective (Ramsey) ultrafilter \(\mathcal U\) on \(\omega\), use the following two countably infinite underlying sets:
\[
I=(\{0\}\times\omega)\sqcup(\{1\}\times\omega),\qquad
J=\omega\times\omega.
\]
A subset of \(I\) is written as a pair \((Y,W)\) of subsets of \(\omega\), one for each copy. Define free ultrafilters
\[
p=\{(Y,W)\in2^I:Y\in\mathcal U\}
\]
and
\[
q=\mathcal U\otimes\mathcal U
=\{X\subseteq J:\{n:X_n\in\mathcal U\}\in\mathcal U\},
\qquad X_n=\{m:(n,m)\in X\}.
\]
The first is the ultrafilter on the first copy, extended by ignoring the second. The second is the ordinary iterated Fubini ultrafilter. These are ultrafilters by the ultrafilter tests for membership and complements, and they omit all finite sets by freeness of \(\mathcal U\).

The Ramsey property used below says that for every two-coloring of \([\omega]^2\) some \(Y\in\mathcal U\) is homogeneous. For clarity this hypothesis is available under CH: enumerate all subsets of \(\omega\) and all two-colorings of pairs in order type \(\omega_1\), and construct an almost-decreasing chain of infinite sets, at each successor refining to decide the next subset and using the infinite Ramsey theorem for the next coloring. At each nonzero limit stage below \(\omega_1\), the earlier chain is countable and has the strong finite intersection property, so take an infinite pseudointersection by the usual increasing diagonal selection. The filter generated modulo finite sets by this chain is free, decides every subset, and has a homogeneous member for every coloring. Thus no large-cardinal or forcing assumption beyond consistency of ZFC is needed for a model containing the required ultrafilter.

## 2. A continuous surjection taking \(p\) onto \(q\)

Choose any fixed bijection \(\theta:\omega\to J\). For \(Y\subseteq\omega\), define its upper triangle
\[
T(Y)=\{(n,m):n<m,\ n,m\in Y\}.
\]
Define
\[
F:2^I\longrightarrow2^J,\qquad F(Y,W)=T(Y)\cup\theta[W].
\]
Each output bit depends on at most two bits of \(Y\) and one bit of \(W\), so \(F\) is continuous on the entire ambient space. It is surjective on the ambient space, by taking \(Y=\varnothing\) and using \(\theta\) to encode any target.

If \((Y,W)\in p\), then \(Y\in\mathcal U\); every row of \(T(Y)\) indexed by \(n\in Y\) contains \(Y\setminus(n+1)\in\mathcal U\). Therefore \(T(Y)\in q\). Upward closure yields \(F(Y,W)\in q\), so \(F[p]\subseteq q\).

For the opposite inclusion let \(X\in q\). Put \(A=\{n:X_n\in\mathcal U\}\in\mathcal U\). Color each unordered pair \(\{n,m\}\), \(n<m\), by 1 if \((n,m)\in X\), and by 0 otherwise. By the Ramsey property choose \(Y_0\in\mathcal U\) homogeneous, and let \(Y=Y_0\cap A\in\mathcal U\). The color cannot be 0: for every \(n\in Y\), the set \(Y\setminus(n+1)\in\mathcal U\) would be disjoint from \(X_n\in\mathcal U\), contradicting the proper filter property. Hence \(T(Y)\subseteq X\). Taking \(W=\theta^{-1}[X]\), we get \((Y,W)\in p\) and
\[
F(Y,W)=T(Y)\cup X=X.
\]
Thus \(F[p]=q\), or \(q\le_c p\) after identifying the countable index sets with \(\omega\).

## 3. A continuous surjection taking \(q\) onto \(p\)

Let \(L=\{(n,m):m<n\}\) be the strict lower triangle of \(J\); it is a countably infinite set disjoint from the diagonal and upper triangle. Fix a bijection \(\eta:\omega\to L\).

Define
\[
H(X)=\{m\in\omega:\text{there exists }n\le m\text{ with }(n,m)\in X\}
\]
and
\[
G:2^J\longrightarrow2^I,\qquad
G(X)=(H(X),\,\eta^{-1}[X\cap L]).
\]
Each bit of \(H(X)\) is a finite disjunction over \(n\le m\), so \(G\) is continuous everywhere. If \(X\in q\), some row \(X_n\) belongs to \(\mathcal U\). The set \(H(X)\) contains \(X_n\setminus n\in\mathcal U\), since for its members \(m\) one has \(n\le m\). Thus \(G(X)\in p\), regardless of the second coordinate.

Conversely, for any \(Y,W\subseteq\omega\) put
\[
X(Y,W)
=\{(n,m):n\le m,\ m\in Y\}\cup\eta[W].
\]
Its lower-triangular part is exactly \(\eta[W]\). Its upper-triangular and diagonal part gives \(H(X(Y,W))=Y\) (if \(m\in Y\) use \(n=0\), and if \(m\notin Y\) no eligible \(n\le m\) contributes). This proves
\(G(X(Y,W))=(Y,W)\) and ambient surjectivity. If \(Y\in\mathcal U\), every row of \(X(Y,W)\) contains \(Y\setminus n\in\mathcal U\), so \(X(Y,W)\in q\). Hence \(G[q]=p\), or \(p\le_c q\).

The finite disjunction, rather than union over all rows, is important for continuity. The ignored copy of \(\omega\) on the \(p\)-side and lower triangle on the \(q\)-side give enough arbitrary bits for the two surjectivity verifications, without compromising ultrafilter membership.

## 4. The spaces cannot be homeomorphic

Recall that a space is completely Baire if all its closed subspaces are Baire. This is an invariant of the space itself.

**The starting \(p\) is completely Baire.** A selective ultrafilter is a P-point, and the ignored-coordinate extension \(p\) is again a P-point. Indeed, if \((Y_n,W_n)\in p\) for every \(n\), take \(Y\in\mathcal U\) with \(Y\subseteq^*Y_n\) for all \(n\); then \((Y,\varnothing)\in p\) is a pseudointersection modulo finite points of the given sequence.

Here one may either use the standard P-point consequence of selectivity or check it directly: for countably many \(Y_n\in\mathcal U\), color \(\{i,j\}\), \(i<j\), by whether \(j\in\bigcap_{k\le i}Y_k\). A homogeneous \(\mathcal U\)-member must have positive color, since fixing one \(i\) in it would otherwise make its cofinite tail disjoint from a member of \(\mathcal U\). Positive homogeneity implies the required pseudointersection.

Every free ultrafilter is nonmeager in its ambient Cantor space: coordinatewise complement is a homeomorphism carrying the ultrafilter to its set-theoretic complement, so meagerness of the ultrafilter would contradict the Baire theorem for the full Cantor space. Now apply the classical theorem of W. Marciszewski: a filter containing the cofinite filter, as a subspace of the Cantor space, is completely Baire if and only if it is a nonmeager P-filter. See *P-filters and hereditary Baire function spaces*, Topology Appl. 89 (1998), 241–247, Theorem 1.2, [DOI:10.1016/S0166-8641(97)00216-2](https://doi.org/10.1016/S0166-8641(97)00216-2). The exact statement is also Theorem 1 in K. Kunen, A. Medini and L. Zdomskyy, *Seven characterizations of non-meager P-filters*, Fund. Math. 231 (2015), [arXiv:1311.1677v2, p. 2](https://arxiv.org/pdf/1311.1677v2#page=2). Since \(p\) is a free ultrafilter and a P-point, all hypotheses hold.

**The Fubini ultrafilter \(q\) is not completely Baire.** An explicit closed non-Baire subspace can be given without any further general theorem about ultrafilters. Let
\[
\mathrm{Fin}=\{z\in2^\omega:\{k:z(k)=1\}\text{ is finite}\}.
\]
Define
\[
e:2^\omega\longrightarrow2^J,\qquad
e(z)=\{(n,m):n\le m\text{ and } z(k)=0\text{ for every }n\le k\le m\}.
\]
Every output bit is determined by finitely many input bits, and the diagonal encodes the input exactly: \((n,n)\in e(z)\) if and only if \(z(n)=0\). Thus \(e\) is a continuous injection from the compact Cantor space into the Hausdorff Cantor space \(2^J\), and is a homeomorphism onto its closed image.

For each \(n\), if \(z(k)=0\) for all \(k\ge n\), the \(n\)-th row of \(e(z)\) contains every \(m\ge n\), hence lies in \(\mathcal U\). If some \(k\ge n\) has \(z(k)=1\), its row is finite (no \(m\ge k\) is in it), hence does not belong to \(\mathcal U\). Therefore the set of good rows is cofinite when \(z\in\mathrm{Fin}\), and is empty otherwise. This gives exactly
\[
e[2^\omega]\cap q=e[\mathrm{Fin}].
\]
The right-hand side is closed in the subspace \(q\). It is countable, nonempty and has no isolated points, since \(\mathrm{Fin}\) is countable and any finite initial specification of a finite-support binary real admits another such real agreeing on that specification. It is therefore meager in itself (the union of its nowhere dense singletons) and not Baire. Equivalently, it is a closed copy of the rationals in \(q\). Thus \(q\) is not completely Baire.

We conclude \(p\not\cong q\) as topological spaces.

## 5. Conclusion and scope

Choose bijections from \(I\) and \(J\) to \(\omega\) to put all definitions literally on the single Cantor space \(2^\omega\). These coordinate relabelings are ambient homeomorphisms preserving ultrafilter membership and freeness. Conjugating the maps \(F,G\) by them now gives two ambient continuous surjections with the exactly required images, while the subspaces remain nonhomeomorphic.

Hence the existence of a selective ultrafilter implies a counterexample to
\[
p\le_c q\ \wedge\ q\le_c p\ \Longrightarrow\ p\equiv_c q.
\]
Since CH suffices for such an ultrafilter, the displayed implication is not a theorem of ZFC, assuming consistency of ZFC. This is a negative answer in the relative-consistency sense, with a stronger failure of abstract homeomorphism. We do not assert that a counterexample exists in every model of ZFC, or settle the structure of all equivalence classes of the preorder.

**Priority check (27 December 2026).** The source's published pp. 14–15 contain the question and exact ambient definition above. The related catalogue [TBE-OP-3012](https://topologybyexample.com/problems/tbe-op-3012.html) also lists the subspace version as open. Searches of source title, exact subquestion, Fubini/homeomorphism keywords, relevant author publications and talk terms, the available WRS paper/answer indices, and publicly indexed Hexagon and aiXiv pages yielded no matching solution. The Marciszewski theorem, selectivity, and the classical Fubini product are explicitly prior ingredients, not new results. Public indexing is not exhaustive; we claim the proof and its precise scope, not a guarantee against unpublished antecedents.
