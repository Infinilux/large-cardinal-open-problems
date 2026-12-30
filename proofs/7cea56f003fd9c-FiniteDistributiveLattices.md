# Relative classification of finite free-open-filter lattices

**Source.** S. Bardyla, J. Šupina and L. Zdomskyy, *Open filters and measurable cardinals*, Archive for Mathematical Logic **65** (2026), 41–70, DOI [10.1007/s00153-025-00985-2](https://doi.org/10.1007/s00153-025-00985-2), [arXiv:2301.08704](https://arxiv.org/abs/2301.08704). [Problem 3.10, published p. 51](https://pmc.ncbi.nlm.nih.gov/articles/PMC12827357/pdf/#page=11) asks for a characterization of the finite lattices that occur as the poset of free open filters of a Hausdorff space.

The paper's Theorem 3.8 gives the necessary distributivity condition. Its Theorem 5.6 realizes finite products of chains using finitely many measurable cardinals, and Example 5.7 realizes two further five-element distributive lattices. We give a uniform construction for **every** finite distributive lattice under the existence of sufficiently many measurable cardinals.

**Scope.** This provides the exact relative classification assuming arbitrarily many finite numbers of measurable cardinals. It does not assert that measurable cardinals are necessary, nor settle the unrestricted-ZFC existence question for a finite nonlinear lattice in the paper's Problem 5.9.

## 1. Statement

Let \(L\) be a nonempty finite distributive lattice, and let \(P\) denote its poset of nonzero join-irreducible elements. If \(|P|\) distinct measurable cardinals exist, then some infinite Hausdorff space \(Z\) has
\[
\mathbf{OF}(Z)\cong L.
\]
Consequently, in ZFC with infinitely many measurable cardinals, a nonempty finite lattice is representable as \(\mathbf{OF}(Z)\) if and only if it is distributive.

## 2. Ultrafilters on finite coordinate layers

By the finite Birkhoff representation theorem, \(L\) is the lattice of downsets of \(P\), ordered by inclusion. Adjoin a new greatest element \(t\) to \(P\), obtaining the finite poset \(P^+=P\cup\{t\}\), of size \(n=|P|+1\). For each \(p\in P^+\) let
\[
a_p=\{q\in P^+:q\le p\}.
\]
The sets \(a_p\) are nonempty and satisfy \(a_p\subseteq a_q\) exactly when \(p\le q\). This encodes the poset into the coordinate subsets of an \(n\)-element coordinate index.

Choose an ordering of the coordinates by \(i<n\), strictly increasing infinite cardinals
\[
\kappa_0=\omega<\kappa_1<\cdots<\kappa_{n-1}
\]
with all \(\kappa_i\), \(i\ge1\), measurable, and free ultrafilters \(U_i\) on \(\kappa_i\), choosing \(U_i\) to be \(\kappa_i\)-complete for \(i\ge1\). If \(n=1\), no measurable cardinal is needed.

For any nonempty coordinate subset \(a\subseteq n\), the rectangle filter
\[
\mathcal U_a=\left\langle\prod_{i\in a} A_i:A_i\in U_i\right\rangle
\]
on \(\prod_{i\in a}\kappa_i\) is an ultrafilter. This is the argument of the source Lemma 5.1 and Corollary 5.2, applied to the selected subset of coordinates. For completeness, proceed by induction on \(|a|\). The singleton case holds by definition. Let \(j=\max(a)\) and \(S=\prod_{i\in a\setminus\{j\}}\kappa_i\), so \(|S|<\kappa_j\). Given \(B\subseteq S\times\kappa_j\), choose for every \(s\in S\) the unique bit \(\epsilon(s)\in\{0,1\}\) such that the \(\epsilon(s)\)-side of the section \(B_s\) belongs to \(U_j\). (Here side \(1\) means \(B_s\), and side \(0\) its complement.) By the ultrafilter on \(S\) there exists a set \(H\) in this ultrafilter on which \(\epsilon\) is constant. By \(\kappa_j\)-completeness the intersection of the chosen sides for all \(s\in H\) belongs to \(U_j\); call it \(K\). Then \(H\times K\) lies entirely in \(B\) or entirely outside \(B\). The inductive filter therefore decides every \(B\), as claimed.

## 3. A space with the prescribed layer order

For each \(i<n\), take the zero-dimensional Hausdorff space
\[
T_i=\kappa_i\cup\{u_i\}
\]
where every point of \(\kappa_i\) is isolated and basic neighborhoods of the new point \(u_i\) are \(A\cup\{u_i\}\) for \(A\in U_i\). These are clopen; the ultrafilter is free, so \(u_i\) can be separated from each isolated point. Form the finite product \(T=\prod_{i<n}T_i\) and let \(z=(u_i)_{i<n}\).

For each \(p\in P^+\), put
\[
D_p=\{x\in T: x_i\in\kappa_i\Longleftrightarrow i\in a_p\}.
\]
Then \(D_p\) is naturally identified with \(\prod_{i\in a_p}\kappa_i\). All these layers are nonempty and pairwise disjoint, and none contains \(z\). Put \(Y=\bigcup_{p\in P^+}D_p\), with the subspace topology of \(T\). Because every basic neighborhood of \(z\) meets every \(D_p\), the point \(z\) belongs to \(\overline Y\setminus Y\). The order of the layers has the following closure implication:
\[
p\le q\quad\Longrightarrow\quad D_p\subseteq\overline{D_q}^{\,T}.
\tag{1}
\]
Indeed, a point in \(D_p\) can be approximated by points in \(D_q\) by moving the coordinates in \(a_q\setminus a_p\) from \(u_i\) to arbitrary elements of any specified \(U_i\)-large neighborhood. The coordinates already in \(a_p\) can be held fixed. The converse also holds, since a coordinate in \(a_p\setminus a_q\) can be isolated by an open singleton.

Let \(\Phi\) be the neighborhood filter of \(z\) traced on \(Y\); thus it consists of the subsets of \(Y\) containing some \(N\cap Y\) for \(N\) a neighborhood of \(z\) in \(T\). It is a proper free regular open filter. Properness follows from \(z\in\overline Y\). Given \(y\in Y\), some \(i\) has \(y_i\in\kappa_i\), so the clopen coordinate section \(x_i=y_i\) is a neighborhood of \(y\) whose complement contains a neighborhood of \(z\). This verifies freeness in the sense of the source. Finally the trace has a clopen base, hence is regular open in the source's terminology.

For each layer \(D_p\), the trace of \(\Phi\) on \(D_p\) is exactly \(\mathcal U_{a_p}\). Finite rectangular basic neighborhoods of \(z\) restrict to precisely these rectangles on \(D_p\). This trace is an ultrafilter by Section 2.

## 4. The possible germs of open sets

For an open subset \(O\subseteq Y\) define its label set
\[
S(O)=\{p\in P^+: O\cap D_p\in\mathcal U_{a_p}\}.
\]
It is an upset of \(P^+\). To see this, suppose \(p\in S(O)\) and \(p\le q\). For any neighborhood \(N\) of \(z\), taken open without loss of generality, \(N\cap O\cap D_p\ne\varnothing\) by the trace-filter property. The set \(N\cap O\) is relatively open in \(Y\); applying (1) to any point of its intersection with \(D_p\), it must also meet \(D_q\). Hence \(O\cap D_q\) meets every member of the trace on \(D_q\). Because that trace is an ultrafilter, \(O\cap D_q\in\mathcal U_{a_q}\), proving upward closure.

Conversely, given any upset \(S\subseteq P^+\), let
\[
V_S=\bigcup_{p\in S}D_p.
\]
This set is open in \(Y\). In fact the union of all \(D_q\) with \(q\ge p\) is the part of \(Y\) on which every coordinate in \(a_p\) is an isolated \(\kappa_i\)-point, an open condition. The upset \(S\) is a union of such principal upsets. Clearly \(S(V_S)=S\).

More precisely, every open \(O\subseteq Y\) is equal to the canonical \(V_{S(O)}\) on some neighborhood trace of \(z\). For each \(p\in P^+\), the trace ultrafilter on \(D_p\) contains either \(O\cap D_p\) or its complement in \(D_p\), according as \(p\in S(O)\) or not. Therefore some basic neighborhood \(N_p\) of \(z\) has
\[
N_p\cap D_p\subseteq
\begin{cases}
O\cap D_p,&p\in S(O),\\
D_p\setminus O,&p\notin S(O).
\end{cases}
\]
Intersecting these finitely many neighborhoods gives \(N\) with
\[
O\cap N=V_{S(O)}\cap N. \tag{2}
\]
This statement concerns equality of the actual subsets of \(Y\) on a common trace, not merely an abstract Boolean-algebra representation.

## 5. Exactly the desired open filters

Consider the interval of free open filters extending \(\Phi\):
\[
I=\{\mathcal F\in\mathbf{OF}(Y):\Phi\subseteq\mathcal F\},
\]
ordered by inclusion. For each nonempty upset \(S\subseteq P^+\), define \(\Phi_S\) to be the filter generated by \(\Phi\cup\{V_S\}\). Every neighborhood of \(z\) meets \(V_S\), so it is proper. Because \(V_S\) is open and \(\Phi\) has a clopen base, it is open; because it extends the free filter \(\Phi\), it is free. Thus \(\Phi_S\in I\).

For any \(\mathcal F\in I\), membership of an open set \(O\) in \(\mathcal F\) is equivalent to \(V_{S(O)}\in\mathcal F\), by (2) and closure of the filter under intersections with its members from \(\Phi\). Let
\[
\mathscr S_{\mathcal F}=\{S:S\text{ is an upset of }P^+,\ V_S\in\mathcal F\}.
\]
This finite family contains \(P^+\), is closed under finite intersections and is upward closed among upsets. Since \(\mathcal F\) is proper, it does not contain the empty upset. In particular
\[
S_0=\bigcap\mathscr S_{\mathcal F}
\]
belongs to the family and is nonempty. The family consists precisely of all upsets containing \(S_0\). It follows that \(\mathcal F=\Phi_{S_0}\): every open member of \(\mathcal F\) contains, on a suitable member of \(\Phi\), the set \(V_{S_0}\), by (2). Such open members form a base of \(\mathcal F\). The other inclusion follows from \(V_{S_0}\in\mathcal F\).

The order comparison is exact:
\[
\Phi_S\subseteq\Phi_R\quad\Longleftrightarrow\quad R\subseteq S.
\tag{3}
\]
One direction is immediate from \(V_R\subseteq V_S\). For the other, if \(p\in R\setminus S\), every member of \(\Phi\) intersects \(D_p\), which lies inside \(V_R\) and is disjoint from \(V_S\). Thus \(V_S\notin\Phi_R\), contradicting \(\Phi_S\subseteq\Phi_R\).

Every nonempty upset \(S\) contains the new greatest element \(t\). Its complement lies in \(P\) and is a downset of \(P\). Conversely each downset \(J\subseteq P\) is the complement in \(P^+\) of a nonempty upset. By (3), the correspondence
\[
J\longmapsto \Phi_{P^+\setminus J}
\]
is an order isomorphism from the downset lattice of \(P\) onto \(I\). Hence \(I\cong L\).

## 6. From the interval to the whole poset

We now use the original paper's [Proposition 4.2, published pp. 53–54](https://pmc.ncbi.nlm.nih.gov/articles/PMC12827357/pdf/#page=13): for a free regular open filter \(\Phi\) on a Hausdorff space \(Y\), there is a space \(Z\) such that \(\mathbf{OF}(Z)\) is order isomorphic to the interval of free open filters on \(Y\) extending \(\Phi\). The proposition is a direct Katětov-extension/Mooney-construction theorem and all its spaces are Hausdorff in the standing conventions of the paper. Its hypothesis has been verified in Section 3, with \(\Phi\) having a clopen free base.

Applying that theorem and Section 5 gives the asserted \(\mathbf{OF}(Z)\cong L\). The construction uses \(|P|\) measurable cardinals, plus a free ultrafilter on \(\omega\); it also covers the one-element lattice.

Conversely, the paper's Theorem 3.8 already implies in ZFC that if \(\mathbf{OF}(Z)\) is a nonempty lattice, it is distributive. This yields the exact claimed relative classification. \(\square\)

## 7. Sharpening the bound by the order dimension

The same construction needs only \(\dim(P)-1\) measurable cardinals when \(P\ne\varnothing\). Here \(\dim(P)\) is the least number of linear orders whose intersection is \(P\). Adjoining a greatest element does not increase this number, since the new element can be placed last in every linear order. When \(P=\varnothing\), the one-element lattice is already covered without any measurable cardinal by Sections 1–6.

Write \(d=\dim(P)\ge1\). Fix linear extensions realizing \(P^+\) and let \(r_i(p)\in\{1,\ldots,|P^+|\}\), \(i<d\), be the position of \(p\) in the \(i\)-th extension. Then
\[
p\le q\quad\Longleftrightarrow\quad
r_i(p)\le r_i(q)\ \text{ for every }i<d.
\]
Choose \(\kappa_0=\omega<\kappa_1<\cdots<\kappa_{d-1}\) with \(\kappa_i\) measurable for \(i\ge1\), and ultrafilters as in Section 2.

Replace the single isolated level of each \(T_i\) by a finite-depth ultrafilter tree
\[
T_i=\kappa_i^{\le N}\qquad(N=|P^+|).
\]
A subset is open if each of its nodes at depth less than \(N\) has a \(U_i\)-large set of immediate successors in the subset. Nodes of length \(N\) are isolated. As in the companion [ascending-order construction](AscendingOmegaPlusOne.md), the topology is Hausdorff with a clopen base: cones are clopen, and the subtree of all descendants of a node whose intermediate prefixes remain in a given open set is clopen and contained in that set. The finite-depth version allows these arguments verbatim at every nonleaf and needs no countable completeness for the first coordinate \(\kappa_0=\omega\).

Let \(u_i\) be the empty-sequence root and \(E_{i,j}=\kappa_i^j\) for \(1\le j\le N\). The neighborhood trace at \(u_i\) on \(E_{i,j}\) is the finite Fubini power \(U_i^{(j)}\): forward inclusion follows by successor induction, and conversely one works backwards from a \(U_i^{(j)}\)-large subset of level \(j\), retaining at each preceding level the nodes with a \(U_i\)-large set of retained successors. After depth \(j\) retain every descendant through depth \(N\). This produces an open root neighborhood contained in the prescribed subset on level \(j\).

For \(i\ge1\), these powers are \(\kappa_i\)-complete. In detail, suppose \(U_i^{(j)}\) is \(\kappa_i\)-complete and \(A_\xi\in U_i^{(j+1)}\) for \(\xi<\eta<\kappa_i\). Intersect the \(\eta\) outer-coordinate \(U_i\)-large sets on which each section of \(A_\xi\) is \(U_i^{(j)}\)-large. On the resulting \(U_i\)-large set, each intersection of the \(\eta\) sections remains large by induction. This proves \(\bigcap_{\xi<\eta}A_\xi\in U_i^{(j+1)}\). The base case is the original measure. Also every positive finite-depth level has cardinality \(\kappa_i\).

In \(T=\prod_{i<d}T_i\), use \(z=(u_i)_{i<d}\) and replace the original layers by
\[
D_p=\prod_{i<d} E_{i,r_i(p)} \qquad(p\in P^+).
\]
Once again all these layers are pairwise disjoint, nonempty, and disjoint from \(z\), and every root neighborhood meets every layer. The layer trace is the rectangular product of the \(U_i^{(r_i(p))}\). The proof in Section 2 applies to these ultrafilters because their underlying sets still have cardinality \(\kappa_i\) and they have the same increasing completeness bounds. This rectangular product is therefore an ultrafilter. Moreover \(D_p\subseteq\operatorname{cl}_T D_q\) whenever \(p\le q\): in each coordinate a node of smaller depth is in the closure of every higher depth, by repeated use of its successor condition. The union of the layers with labels \(q\ge p\) is the intersection with \(Y=\bigcup D_p\) of the product of the open coordinate tails of depths at least \(r_i(p)\). Thus every canonical upset union is open. The neighborhood trace on \(Y\) is free with a clopen base, by separating any nonroot coordinate from its root.

The entire finite-germ and interval argument of Sections 4–6 now applies without change. It yields the stronger bound
\[
\boxed{\quad\dim(P)-1\text{ measurable cardinals suffice if }P\ne\varnothing.\quad}
\]
The case \(d=1\) consists of finite chains and requires no measurable cardinal, as was already known from the source Theorem 4.8. The improvement matters for more general finite join-irreducible posets of small order dimension.


## Scope, dependencies and priority

The necessary condition, realization of a free regular open filter interval, and ultrafilter product criterion are cited results from the source paper, not claimed here as new. The contribution is the layer construction indexed by the principal ideals of an arbitrary finite poset, rather than only the product-of-chains and two particular five-element examples in the paper. It provides a uniform sufficiency proof for every finite distributive lattice, with an explicit finite large-cardinal bound sharpened to one less than the order dimension of the nonempty join-irreducible poset. It makes no claim about the necessity of that bound, about all lattices under ZFC alone (Problem 5.9), or about infinite well-ordered filter lattices (Problem 4.19).

Public indexed searches of the title, DOI, problem number, relevant author pages, Hexagon/aiXiv/Transoperability site queries, and WRS/repository records found no matching general finite-distributive realization. Such searches are provisional; they are not a guarantee of global novelty. This is a paper-proof candidate, not a Lean formalization or refereed result.
