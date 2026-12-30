# Deletion–contraction certificates for Pierson–Samanta's four eight-vertex pairs

This answers the explanation branch of [Laura Pierson and Soham Samanta, Question 2.24, p. 17](https://arxiv.org/pdf/2508.17682#page=17) for all four displayed pairs (pp. 4–5). The [construction branch is treated separately](KromaticOneStepConstruction.md). The paper already establishes the four equalities computationally; the result here is their explanation by the deletion–contraction relation. The certificates below use finite sums of explicitly given monomials.

## Deletion–contraction in complementary notation

For a vertex-weighted graph \(H\), let \(F(H)\) be its clique-cover polynomial: sum over all families of distinct nonempty cliques covering all vertices, with a factor \(u_d\) for each clique of total weight \(d\). The linear map taking \(u_{d_1}\cdots u_{d_k}\) to the Kromatic symmetric function of the complete graph with vertex weights \(d_1,\dots,d_k\) sends \(F(H)\) to the Kromatic symmetric function of \(\overline H\). Indeed, each color has one nonempty carrier clique in \(H\). Group the colors by their distinct carriers: the sets of colors for different carriers are disjoint and nonempty, precisely the color assignments on the indicated weighted complete graph.

For unit-weight \(H\), set \(M_A(H)=\sum_{D\subseteq A} F(H-D)\). Apply [Crew–Pechenik–Spirkl, Proposition 3.6, eq. (3.1)](https://arxiv.org/pdf/2301.02177#page=8) to the nonedge \(ab\) of the complement of \(H+ab\). In complementary notation the five terms give \(F(H)\) plus
\[
\sum_{D\subseteq \{a,b\}} F\big((H-D)\text{ with a new weight-2 vertex joined exactly to }N_H(a)\cap N_H(b)\big).
\tag{1}
\]
The identity at the polynomial level follows by taking the cliques containing both \(a,b\), replacing that pair in each by the new vertex, and leaving other cliques unchanged. If no clique contains both there is the \(F(H)\) term. Otherwise, the vertices in \(D\) are exactly the endpoints not covered by any of the other cliques. This is a reversible partition into the five CPS cases; it also applies with nonunit weights, with the new weight the sum of the endpoint weights.

If \(ab\) creates no triangle, (1) becomes \(u_2M_{\{a,b\}}(H)\). If it creates exactly one triangle \(abc\), the new vertex is joined just to \(c\). Resolve that single edge by the same relation with endpoint weights 2 and 1. The isolated-weight-2 term gives \(u_2M_{\{a,b\}}(H)\). The edge contribution gives \(u_3(1+u_2)M_{\{a,b,c\}}(H)\): the weight-3 replacement is isolated, \(c\) can be deleted or retained, and the unused weight-2 endpoint can either be deleted or retained as an isolated vertex. Thus
\[
F(H+ab)-F(H)=u_2M_{\{a,b\}}+(1+u_2)u_3 M_{\{a,b,c\}}
\tag{2}
\]
in the one-triangle case. Finally if adding two edges \(e,f\) creates no triangle, two applications give
\[
F(H+e+f)-F(H)=u_2(M_e+M_f)+u_2^2 M_{e\cup f}.
\tag{3}
\]
Indeed, when evaluating \(M_f(H+e)-M_f(H)\), the difference is zero unless the deleted set lies in \(f\setminus e\). Applying (1) in the remaining graphs and summing over the additional deletions in \(e\) enumerates all subsets of \(e\cup f\) exactly once. This covers even the case of a shared endpoint.

## Explicit certificates

In each row \(H\) is the common spanning subgraph of the two **complements**, on vertex labels as in the paper, read from top to bottom. The last columns give their added edges.

| Pair | \(E(H)\) | Left | Right |
|:---:|:---|:---|:---|
| 1 | 15 17 23 24 27 28 35 36 38 46 47 58 67 | 18 | 16 |
| 2 | 17 18 23 24 27 28 36 38 46 67 | 15 35 | 45 58 |
| 3 | 17 18 24 26 38 45 47 56 | 37 28 | 23 68 |
| 4 | 18 23 27 28 35 36 67 | 14 46 | 15 45 |

Pair 1 creates just triangle \(158\) on the left and \(167\) on the right. In pairs 2–4 no new triangle is created. None of the base graphs has a clique of size at least four, as is also checked from the edge table.

Put \(x=-(1+u_1)\), \(y=1+u_2\), \(z=1+u_3\). For each base graph the following evaluation suffices:
\[
M_A(H)=\sum_{S\supseteq A} x^{|S|}y^{e_H(S)}z^{t_H(S)}.
\tag{4}
\]
To see this, use inclusion–exclusion on uncovered vertices in \(H-D\): \(F(H-D)=\sum_{S\subseteq V\setminus D}(-1)^{8-|D|-|S|}(1+u_1)^{|S|}y^{e_H(S)}z^{t_H(S)}\). The edge and triangle counts refer to the induced graph on \(S\), and the sign uses the fact that the graph has eight vertices. Summing over \(D\subseteq A\) cancels all \(S\) not containing \(A\).

Define \(P\) as the sum of \(M_e\) over added left edges minus that over added right edges. In pair 1 put \(Q=M_{158}-M_{167}\); in the other rows let \(Q\) be \(M_{e\cup f}\) for the left minus that for the right. Using (4), the factorizations are
\[
\begin{array}{c|c|l}
\text{pair}&P&Q\\ \hline
1& y(z-1)R&-(y-1)R\\
2&0&0\\
3&-(y-1)Q&-x^4y(y-1)(1+x+xy+x^2y^2)\\
4&-(y-1)Q&x^4(y-1)(1+3xy+x^2y^2+2x^2y^3+x^3y^5)
\end{array}
\]
where \(R=x^4y^2[1+2xy+xy^2+x^2y^3+x^2y^4(1+z)+x^3y^7z^2]\).
These entries can be checked directly with the edge lists: for each \(A\) start at \(S=A\); for each vertex outside \(A\) either retain \(S\) or adjoin the vertex \(v\), multiplying its monomial by \(x y^{|N_H(v)\cap S|}z^{e_H(N_H(v)\cap S)}\). This is (4) written as a finite multiplication-and-addition rule, not a check of finitely many Kromatic coefficients.

In row 1, the difference of the clique-cover polynomials is \((y-1)P+y(z-1)Q=0\) by (2). In each other row it is \((y-1)P+(y-1)^2Q=0\) by (3). Passing through the linear map above gives equality of the full Kromatic symmetric functions in all four cases. \(\square\)
