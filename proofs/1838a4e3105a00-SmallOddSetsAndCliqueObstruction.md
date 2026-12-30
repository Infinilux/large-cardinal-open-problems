# Ore condition for small prescribed odd sets and a remaining clique obstruction

Source: Wang–Wu, [Subcubic spanning trees with a prescribed set of odd-degree vertices](https://arxiv.org/pdf/2612.41223#page=12), Question 4.2. We prove the ordinary Ore condition \(d(x)+d(y)\ge n+1\) for distinct nonadjacent vertices suffices for every nonempty even \(S\) of size at most six, and reduce the general potential obstruction to a specific omitted clique structure. The general question remains open.

Use the source's notion of admissible tree: it contains every vertex outside \(S\), has leaves and degree-three vertices in \(S\), and has degree two at every other included vertex. The omitted set \(R\) is a subset of \(S\). Let \(L,C\) be leaves and degree-three vertices, \(r=|R|\). Then
\[
 S=R\dot\cup L\dot\cup C,\quad |L|=|C|+2,\quad r\equiv0\pmod2.
\]
Under ordinary Ore the initialization in source Proposition 2.4 still supplies an admissible tree (its proof uses only the nonadjacent-pair degree sum). Choose one \(T\) of maximum order, and among those with minimum \(e(G[R])\). Suppose \(r>0\). By the original Lemma 3.1, valid under ordinary Ore because its insertion lemma uses only nonadjacent pairs, each leaf has at most one neighbor in \(R\), and for each \(z\in R\),
\[
 b_z=d_L(z)-d_C(z)\ge r+1-d_R(z)\ge2 .
\]
Maximality of the tree supplies the hypothesis of Lemma 3.1, regardless of the number of edge changes. Therefore
\[
 |L|\ge e(L,R)=\sum_{z\in R}d_L(z)\ge2r,
 \quad |S|=r+2|L|-2\ge5r-2\ge8 .
\]
This contradiction proves Question 4.2 for \(|S|=2,4,6\).

## Structure of an extremal omitted set

The source explicitly identifies the only use of the stronger adjacent-pair condition (D) as equation (9) inside Lemma 3.2. If \(R\) is independent, no such adjacent-pair use is needed: the independent branch of the proof of Proposition 3.4 therefore supplies an extension or a reduction in the number of omitted edges, both impossible for our choice of \(T\). Hence \(G[R]\) has at least one edge.

Write \(B_z=N_G(z)\cap V(T)\), \(L_0=\{a\in L:d_R(a)=0\}\), \(C_0=\{a\in C:d_R(a)=0\}\). Every omitted nonisolated vertex \(z\) has \(B_z\) independent in \(T\): if both endpoints of a tree edge belonged to \(B_z\), subdivide the edge using \(z\) and attach an omitted neighbor as a new leaf. This gives an admissible tree adding two vertices, contradicting maximality. For any omitted vertex whose \(B_z\) is independent in \(T\), let \(h_z\) count tree edges with neither endpoint in \(B_z\). The source's equations (7),(8), requiring no stronger hypothesis, yield
\[
 |C_0|\ge |L_0|-2+\sum_{z\in R}b_z,\qquad
 h_z=n-r-1-2|B_z|+b_z .
\]
Suppose that \(y,z\) are distinct nonisolated vertices of \(G[R]\) and either are nonadjacent or satisfy \(d_G(y)+d_G(z)\ge n+1\). Their neighborhoods are tree-independent, and summing the second identity with the indicated degree-sum bound gives
\[
 h_y+h_z\le b_y+b_z-2r-4+2d_R(y)+2d_R(z)
            \le b_y+b_z+2r-8 .
\]
The first inequality and \(b_w\ge2\) for the other vertices give
\[
 |C_0|\ge b_y+b_z+2(r-2)-2\ge h_y+h_z+2 .
\]
Choose the endpoint \(z\) with smaller \(h\), so \(|C_0|\ge2h_z+2\). Every vertex in \(C_0\) is outside \(B_z\); at most \(2h_z\) of them are incident with a tree edge with neither endpoint in \(B_z\). Thus some \(c\in C_0\) has all its tree neighbors in \(B_z\). Replace \(c\) by \(z\), joining \(z\) to the three former tree neighbors of \(c\). This preserves tree order, degree prescription and admissibility. The new omitted set replaces \(z\) by \(c\), and \(c\) has no old omitted neighbor, so the number of omitted edges drops by \(d_R(z)>0\). Contradiction.

Consequently **all nonisolated omitted vertices form a clique with all edge degree sums at most \(n\)**; all remaining omitted vertices are isolated. In particular any potential counterexample must have at least eight prescribed odd-degree vertices and a maximal admissible tree of this reduced bad-clique type. The general possibility of eliminating such a clique is not established here.

This is a genuine partial result beyond the stronger degree-sum theorem in the source, not a complete answer to Question 4.2. Independent mathematical checking completed; external review pending.
