# A well-ordered infinite free-open-filter lattice from one measurable cardinal

**Source problem.** S. Bardyla, J. Šupina and L. Zdomskyy, *Open filters and measurable cardinals*, Archive for Mathematical Logic **65** (2026), 41–70, DOI [10.1007/s00153-025-00985-2](https://doi.org/10.1007/s00153-025-00985-2), [arXiv:2301.08704](https://arxiv.org/abs/2301.08704). [Problem 4.19, published p. 62](https://pmc.ncbi.nlm.nih.gov/articles/PMC12827357/pdf/#page=22) asks whether a Hausdorff space can have its poset of free open filters order isomorphic to an infinite ordinal, **in the usual ascending order**.

**Result.** Assuming the existence of one measurable cardinal, there is such a Hausdorff space with
\[
\mathbf{OF}(X)\cong(\omega+1,\le).
\]
This is a positive relative-consistency answer and not a ZFC-alone existence proof. It is distinct from the authors' Corollaries 4.15 and 4.16, whose ordinal order is reversed. The ambient space used below is not scattered, so the result does not conflict with the source Lemma 4.17 excluding infinite ascending well-orders for scattered spaces.

## 1. An ultrafilter tree topology

Let \(\kappa\) be a measurable cardinal and \(U\) a free countably complete ultrafilter on \(\kappa\) (a normal measure suffices). On the set
\[
T=\kappa^{<\omega}
\]
of finite sequences define a topology by declaring \(G\subseteq T\) open if and only if
\[
s\in G\quad\Longrightarrow\quad
\{i<\kappa:s^\frown i\in G\}\in U. \tag{1}
\]
The empty set and full space satisfy (1). Arbitrary unions satisfy (1), since for a point in a union its set of successors in one containing member is \(U\)-large and contained in its successor set in the union. Finite intersections satisfy (1) by finite completeness of \(U\). In fact countable intersections satisfy (1) by countable completeness of \(U\). Thus this really is a topology, and \(T\) is a \(P\)-space in the sense that countable intersections of open sets are open.

For any \(s\in T\), its cone \(C_s=\{t:s\subseteq t\}\) is clopen. Every node in the cone has all successors in it. A node outside the cone has at most one immediate successor in the cone; its other successors form a member of the free ultrafilter \(U\). Distinct nodes are separated by a cone and its complement, so the space is Hausdorff.

There is a clopen base. If \(s\in G\) with \(G\) open, take the subtree
\[
H=\{t:s\subseteq t\text{ and }t\restriction j\in G
               \text{ for each }|s|\le j\le |t|\}.
\]
For each \(t\in H\), the \(U\)-large set of successors of \(t\) in \(G\) is exactly its set of successors in \(H\), so \(H\) is open. If \(t\notin H\) extends \(s\), it has already left \(G\) somewhere along that prefix interval and none of its successors belongs to \(H\). If it does not extend \(s\), at most one successor belongs to \(H\). In either case \(T\setminus H\) is open. This clopen \(H\) contains \(s\) and lies in \(G\).

Write \(r\) for the empty sequence, let \(Y=T\setminus\{r\}\), and for \(n=1,2,\ldots\) let
\[
D_n=\kappa^n\subseteq Y.
\]
Every neighborhood of the root meets every \(D_n\), by iterating (1) finitely many times. More generally,
\[
D_m\subseteq\operatorname{cl}_Y(D_n)\qquad(1\le m\le n). \tag{2}
\]
Indeed any open neighborhood of a node of length \(m\) in \(Y\) contains a successor at length \(m+1\) and so, inductively, an extension at length \(n\).

Let \(\Phi\) denote the neighborhood filter of \(r\) traced on \(Y\). It is proper because every neighborhood meets \(D_1\). It is free in the precise sense of the source: for \(s\in Y\), the cone \(C_s\cap Y\) is a neighborhood of \(s\), and its complement in \(Y\) belongs to \(\Phi\), because \(T\setminus C_s\) is a clopen neighborhood of \(r\). It is regular open because it has a clopen base.

## 2. The traces on levels are finite Fubini powers

Use the iterated **Fubini product**, not the rectangular product, to define ultrafilters \(U^{(n)}\) on the levels. Explicitly \(U^{(1)}=U\), and
\[
A\in U^{(n+1)}
\Longleftrightarrow
\{i<\kappa:\{s\in\kappa^n:(i)^\frown s\in A\}\in U^{(n)}\}\in U .
\tag{3}
\]
A finite induction verifies the ultrafilter property of each \(U^{(n)}\).

The trace of \(\Phi\) on \(D_n\) is precisely \(U^{(n)}\). For the forward inclusion, (1) implies that a root neighborhood \(G\) contains \(U\)-many first successors; below each of these, its intersection with the corresponding descendant tree satisfies (1) with that successor as root. Induction using (3) gives
\[
G\cap D_n\in U^{(n)} .
\]
Supersets of such traces are also in \(U^{(n)}\).

For the converse, let \(A\in U^{(n)}\). Starting with \(A_n=A\), work backwards to obtain \(A_{j}\subseteq\kappa^j\) for \(j=n-1,n-2,\ldots,0\), where
\[
A_j=\{s\in\kappa^j:\{i:s^\frown i\in A_{j+1}\}\in U\}.
\]
The definition of the Fubini product implies \(r\in A_0\). Form a rooted subtree by retaining, at each depth \(j\le n\), the nodes whose prefixes of all lengths \(k\le j\) belong to \(A_k\), and beyond depth \(n\) retaining every descendant of each retained depth-\(n\) node. Every retained node at depth \(j<n\) has a \(U\)-large set of retained immediate successors by the definition of \(A_j\). At larger depths all successors are retained. Thus the subtree is an open root neighborhood, and its trace on \(D_n\) is contained in \(A\). This proves the reverse inclusion of the traces.

## 3. Classification of open germs at the root

For an open subset \(O\subseteq Y\), let
\[
S(O)=\{n\ge1: O\cap D_n\in U^{(n)}\}.
\]
This is an upward-closed subset of the positive integers. Indeed, if \(m\in S(O)\) and \(n\ge m\), every open root neighborhood \(G\) meets \(O\cap D_m\) by the trace-ultrafilter identity. Then \(G\cap O\) is relatively open in \(Y\) and meets \(D_m\); by (2) it also meets \(D_n\). Therefore \(O\cap D_n\) meets every member of the trace ultrafilter on \(D_n\), and so belongs to that ultrafilter.

Consequently \(S(O)\) is either empty or a tail \(\{n:n\ge m\}\) for some positive integer \(m\). Define the canonical open tails of \(Y\) by
\[
V_m=\bigcup_{n\ge m}D_n.
\]
They are open by (1), and \(S(V_m)=\{n:n\ge m\}\).

Moreover the pattern \(S(O)\) determines the germ of \(O\) on a member of \(\Phi\). For every \(n\), use its trace ultrafilter to choose an open root neighborhood \(G_n\) with
\[
G_n\cap D_n\subseteq
\begin{cases}
O,&n\in S(O),\\
Y\setminus O,&n\notin S(O).
\end{cases}
\]
The set \(G=\bigcap_{n\ge1}G_n\) is an open root neighborhood by the \(P\)-space property. If \(S(O)=\varnothing\) then \(G\cap O=\varnothing\). If \(S(O)=\{n:n\ge m\}\) then
\[
G\cap O=G\cap V_m. \tag{4}
\]
All equalities here are between actual subsets on a member of \(\Phi\); no mere level-by-level equivalence is substituted for the simultaneous equality. The countable completeness assumption on \(U\) is used exactly in this step (via the \(P\)-space property).

## 4. The complete ascending chain of extending filters

For each positive integer \(m\) let \(\Phi_m\) be the filter generated by \(\Phi\cup\{V_m\}\). These are free open filters. Properness holds because every root neighborhood meets every \(D_n\) for \(n\ge m\). Freeness is inherited from \(\Phi\), and openness follows from the open bases and openness of \(V_m\).

Since \(V_1=Y\), we have \(\Phi_1=\Phi\). Since the \(V_m\)'s are decreasing,
\[
\Phi_1\subsetneq\Phi_2\subsetneq\cdots . \tag{5}
\]
In fact \(V_{m+1}\notin\Phi_m\): every member \(B\in\Phi\) meets \(D_m\), so \(B\cap V_m\) cannot be a subset of \(V_{m+1}\). Put
\[
\Phi_\infty=\bigcup_{m\ge1}\Phi_m.
\]
The union of this increasing chain is again a proper free open filter and contains each \(\Phi_m\) strictly.

There are no other free open filters extending \(\Phi\). Let \(\mathcal F\) be such a filter. Any open \(O\in\mathcal F\) cannot have \(S(O)\) empty, since by Section 3 it would then be disjoint from a member of \(\Phi\subseteq\mathcal F\). If \(S(O)\) is the tail beginning at \(m\), equation (4), the filter axioms and \(\Phi\subseteq\mathcal F\) show
\[
O\in\mathcal F\quad\Longleftrightarrow\quad V_m\in\mathcal F.
\]
Hence the whole open-base filter is determined by
\[
J=\{m\ge1:V_m\in\mathcal F\}.
\]
This is a nonempty initial segment of the positive integers: it contains \(1\), and \(V_m\subseteq V_k\) whenever \(k\le m\). If \(J=\{1,\ldots,m\}\), equation (4) applied to every open member of \(\mathcal F\) implies \(\mathcal F=\Phi_m\). If \(J\) is all positive integers, the same argument gives \(\mathcal F=\Phi_\infty\). Conversely, \(\Phi_m\) and \(\Phi_\infty\) indeed have exactly the stated index sets, by strictness in (5).

This proves the exact ascending-order isomorphism
\[
\{\mathcal F\in\mathbf{OF}(Y):\Phi\subseteq\mathcal F\}
\ \cong\ (\omega+1,\le).
\]

## 5. Realization as all free open filters of one space

Apply the original paper's Proposition 4.2 (published pp. 53–54), which converts the interval of free open filters extending a given free regular open filter on a Hausdorff space into the whole poset \(\mathbf{OF}(X)\) of a Hausdorff space \(X\), via a Katětov-extension construction. Section 1 established that \(\Phi\) is free and regular open with \(Y\) Hausdorff. Therefore
\[
\mathbf{OF}(X)\cong(\omega+1,\le)
\]
as required. No claim that \(X\) is regular or scattered is needed. \(\square\)

## Scope and priority

The interval-realization step is an explicit application of the authors' Proposition 4.2. The countably complete successor-filter topology is an elementary tree construction; the key contribution is using the simultaneous open-germ classification to obtain an exact ascending \(\omega+1\) interval. This contrasts with the reverse-order constructions already established in the source. The implication from one measurable cardinal is proved, but neither removal of that assumption nor a matching consistency-strength lower bound is claimed.

The published problem, arXiv listing, author publication page, repository backlog, WRS indexes, and public indexed searches (including title/author and exact problem wording on Hexagon, aiXiv and Transoperability) were checked without finding this specific ascending-order solution. These checks are provisional and do not exclude an unindexed prior answer. This is a paper-proof candidate, not a formalized or refereed theorem.
