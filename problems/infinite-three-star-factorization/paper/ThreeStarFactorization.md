# A factorization of the countable complete graph into 3-stars

## The question

Costa and Traetta, *Factorizing the Rado graph and infinite complete graphs*, Ars Mathematica Contemporanea **24** (2024), #P1.02, [DOI 10.26493/1855-3974.2616.4a9](https://doi.org/10.26493/1855-3974.2616.4a9), [§4, pp. 10–14](https://amc-journal.eu/index.php/amc/article/download/2616/1981#page=10), define a \(k\)-star \(S_k\) to be the disjoint union of \(k\) countably infinite stars and leave the existence of an \(S_3\)-factorization of \(K_{\mathbb N}\) open. Their Propositions 4.1 and 4.4 give nonexistence for \(k=1,2\); Proposition 4.5 gives existence for \(k\ge4\). Proposition 4.6 rules out a particular cyclic-translation strategy for \(k=3\), not all factorizations.

We settle the missing case positively.

**Theorem.** The edges of the countably infinite complete graph can be partitioned into spanning subgraphs, each of which is the vertex-disjoint union of three countably infinite stars.

In particular, together with the published results for \(k\ne3\), \(K_{\mathbb N}\) has an \(S_k\)-factorization precisely for the positive integers \(k\ge3\).

## 1. A tree of triples

Construct a countable bipartite tree \(T\) with a bipartition \(X\sqcup\mathcal E\). Regard the members of \(X\) as the vertices of our complete graph and the members \(E\) of \(\mathcal E\) as row labels. Each row is incident with exactly three point vertices, which we also denote by the three-element set \(E\subset X\). Each point vertex is incident with infinitely many rows. Furthermore give each row \(E\) a colour \(c(E)\in\mathbb N\) such that at each point there are infinitely many incident rows of each colour.

Here is an explicit construction, to avoid any existence assumptions about infinite trees. Begin with one point \(o\). Whenever a point \(x\) is first constructed, adjoin, for every pair \((n,m)\in\mathbb N^2\), one fresh row \(E(x,n,m)\) incident with \(x\) and two fresh points incident with that row. Give those rows colour \(n\); repeat for all new points through the natural-number levels. Every nonroot vertex (whether point or row) has exactly one parent, and all other edges go to its fresh children. Thus the incidence graph is connected and has no cycle. Each row has degree three, and each point has countably infinitely many incident rows of each colour. Every level is countable, so both \(X\) and \(\mathcal E\) are countably infinite.

Distances \(d_T\) and paths below refer always to the bipartite incidence tree \(T\), not the complete graph on \(X\).

A point pair \(\{x,y\}\in[X]^2\) is **short** if the two points lie in a common row (equivalently \(d_T(x,y)=2\)). By acyclicity, they lie in at most one common row. Call every other pair **long**, equivalently \(d_T(x,y)\ge4\).

For each row \(E\) and point \(v\notin E\), introduce a demand \((E,v)\): the designated spanning star forest at row \(E\) must have \(v\) as a leaf adjacent to one of its three intended centres in \(E\). It is enough to assign each demand exactly one point pair \(\{v,u\}\), with \(u\in E\), in such a way that:

1. every pair in \([X]^2\) is assigned to exactly one demand;
2. for every \(E\in\mathcal E\) and every \(u\in E\), infinitely many demands at row \(E\) are assigned a pair whose centre is \(u\).

We first assign all demands bijectively to the long pairs, and then insert the short pairs without losing any long pair or condition 2.

## 2. A bijection between demands and long pairs

For two distinct rows \(E,F\in\mathcal E\), write \(p(E,F)\in E\) for the first point vertex on the unique tree path from the row vertex \(E\) to the row vertex \(F\). Define

\[
 E_F=E\setminus\{p(E,F)\},\qquad F_E=F\setminus\{p(F,E)\}.
\]

These are two-element sets, and they are disjoint. To see why, each point in \(E_F\) lies off the path from \(E\) to \(F\), at the \(E\)-end, and each point in \(F_E\) lies off that path at its other end. An overlap would give a different path in the tree (including when \(E,F\) share a point, in which case that common point is precisely the deleted point). In fact \(E_F\cap F=F_E\cap E=\varnothing\): any point lying in both rows must be the first and last point of the length-two path joining them. For every \(a\in E_F\) and \(b\in F_E\), the unique path from \(a\) to \(b\) starts \(a,E\), follows the row-to-row path to \(F\), and ends \(F,b\). Therefore the pair is long.

Conversely, any long pair has at least two row vertices on its unique tree path; let \(E,F\) be its first and last row vertices. Its endpoints then belong to \(E_F\) and \(F_E\), respectively. The unordered pair of endpoint row vertices is uniquely determined by the long pair. Hence the four-element sets

\[
 \mathcal L(E,F)=\{\{a,b\}:a\in E_F,\ b\in F_E\},
 \quad \{E,F\}\in[\mathcal E]^2,
\]

partition the set of all long pairs.

The same indexing partitions all the demands into four-element sets

\[
 \mathcal D(E,F)
 = \{(E,b):b\in F_E\}\ \cup\ \{(F,a):a\in E_F\}.
\]

Indeed, the displayed pairs are valid demands, since their leaf points do not lie in their designated row. Given any demand \((E,v)\), take \(F\) to be the final row vertex on the unique path from the row vertex \(E\) to the point \(v\). Since \(v\notin E\), this final row is different from \(E\), and \(v\in F_E\). Thus the demand belongs to the displayed class for \(\{E,F\}\). No other class can contain it: the class determines a path ending in \(F,v\), so \(F\) must be the final row.

For each unordered row pair fix one order \(E,F\), label \(E_F=\{a_0,a_1\}\), \(F_E=\{b_0,b_1\}\), and define the assignment \(A_0\) on the four demands by

\[
\begin{array}{c|c}
\text{demand} & \text{assigned point pair}\\\hline
(E,b_0)&\{b_0,a_0\}\\
(E,b_1)&\{b_1,a_1\}\\
(F,a_0)&\{a_0,b_1\}\\
(F,a_1)&\{a_1,b_0\}.
\end{array}
\]

This is a bijection from \(\mathcal D(E,F)\) to \(\mathcal L(E,F)\), in which the demand's leaf is one endpoint and the other is a centre of the appropriate row. Taken over all unordered row pairs these tables yield a bijection \(A_0\) from all demands to all long pairs.

Two features of \(A_0\) will be used.

**Away-centre property.** Let \((E,v)\) be any demand. Let \(u\) be the point of \(E\) through which the path from \(E\) to \(v\) starts. The centre in \(A_0(E,v)\) is one of the other two points \(w\in E\setminus\{u\}\). This follows directly from the four-demand partition, with \(F\) the last row on the path to \(v\): \(p(E,F)=u\). Consequently

\[
 d_T(v,w)=d_T(v,u)+2.
 \tag{1}
\]

**Infinite leaf multiplicity.** Fix a row \(E\) and \(a\in E\). Choose a different centre \(u\in E\). There are infinitely many rows \(F\ne E\) incident with \(u\). For each such \(F\), the unique row-to-row path from \(E\) to \(F\) is \(E,u,F\). Thus \(E_F=E\setminus\{u\}\) contains \(a\). In the table for \(E,F\), the two demands at row \(E\) are sent to the two distinct centres of \(E_F\), one each. In particular, precisely one of those two demands uses \(a\). These demands are distinct for distinct \(F\) by the demand partition proved above. Hence \(A_0\) assigns infinitely many leaves to each centre at each row.

## 3. Inserting the missing short pairs

The short pairs form a countably infinite set: each row supplies three of them and no two rows supply the same pair. Enumerate them without repetition as

\[
 \{v_n,u_{n,0}\}, \qquad n\in\mathbb N,
\]

where an order of the two endpoints is chosen for each pair. For every \(n\), we construct an infinite sequence of points \(u_{n,j}\) and rows \(E_{n,j}\), with \(j\in\mathbb N\). The point \(v_n\) remains fixed.

Given \(u_{n,j}\), choose a row \(E_{n,j}\) incident with \(u_{n,j}\), of colour \(n\), other than the unique row on the path from \(u_{n,j}\) toward \(v_n\). Such a row exists by the construction of the tree. The unique path from \(v_n\) to \(E_{n,j}\) reaches that row through \(u_{n,j}\), so \(v_n\notin E_{n,j}\) and \((E_{n,j},v_n)\) is a valid demand. Define \(u_{n,j+1}\) by

\[
 A_0(E_{n,j},v_n)=\{v_n,u_{n,j+1}\}.
\]

By the away-centre property, \(u_{n,j+1}\ne u_{n,j}\) and

\[
 d_T(v_n,u_{n,j+1})=d_T(v_n,u_{n,j})+2.
\]

In particular, induction gives \(d_T(v_n,u_{n,j})=2+2j\). All these points are different from \(v_n\), and the rows \(E_{n,j}\) are pairwise distinct within this sequence (their distances from \(v_n\) are \(3+2j\)). Furthermore, the row sequences for different \(n\) are disjoint because each uses only its own row colour \(n\). We may construct every sequence from \(A_0\) independently, without making any modifications until all of them are specified.

Now change \(A_0\) on these demands, simultaneously, by the rule

\[
 A(E_{n,j},v_n)=\{v_n,u_{n,j}\}
 \qquad(n,j\in\mathbb N).
 \tag{2}
\]

Leave every other demand unchanged. There is no ambiguity because the selected rows are all different. The new pair assigned in (2) is still a permitted pair: the leaf \(v_n\) lies outside its row, and the new centre \(u_{n,j}\) lies in the row \(E_{n,j}\).

For a fixed \(n\), the sequence of previous pairs of the selected demands was

\[
 \{v_n,u_{n,1}\},\ \{v_n,u_{n,2}\},\ \{v_n,u_{n,3}\},\ldots.
\]

All are long pairs; they are distinct by their strictly increasing distances from \(v_n\). The new sequence of assigned pairs is

\[
 \{v_n,u_{n,0}\},\ \{v_n,u_{n,1}\},\ \{v_n,u_{n,2}\},\ldots.
\]

Therefore this change covers the initial short pair in addition to every formerly assigned pair of its chain, exactly once each. It introduces no duplicate long pair elsewhere. Here is a full disjointness check, since different chains need not have disjoint sets of point vertices: the selected demands for different \(n\) are disjoint, and \(A_0\) is injective. Hence their sets of formerly assigned long pairs are disjoint, also disjoint from all long pairs assigned to unchanged demands. The initial short pairs for the different chains are distinct by enumeration and cannot coincide with any long pair. For each chain its new image consists exactly of its own old image and its own short pair, so these new images and the unchanged image are pairwise disjoint. Taking their union gives every long pair and every short pair. This proves that \(A\) is a bijection between the demands and \([X]^2\).

Finally, each row occurs in at most one selected demand in all chains: within a chain the row distances strictly increase, and across chains the row colours differ. Thus at most one leaf at each row changes its centre under (2). Every centre originally had infinitely many leaves. After changing at most one leaf at that row each centre still has countably infinitely many.

## 4. The desired factorization

For each row \(E\in\mathcal E\), define a graph \(G_E\) with vertex set \(X\) by putting in it exactly the edges

\[
 \{A(E,v):v\in X\setminus E\}.
\]

Every point of \(X\setminus E\) has degree one in this graph and is adjacent to a point in \(E\); the three centres are mutually nonadjacent and each has countably infinitely many leaves. Hence \(G_E\cong S_3\) and it is spanning. The bijectivity of \(A\) proves that the edge sets of the \(G_E\) partition the edge set of the complete graph on \(X\). Since \(X\) is countably infinite, relabel it bijectively by \(\mathbb N\) to obtain the required \(S_3\)-factorization of \(K_{\mathbb N}\). ∎

## Scope and priority

This is a complete ZFC paper proof of the specific \(k=3\) case left open in Section 4 of the published 2024 article; it uses an incidence tree and a countable collection of infinite shifts, not the cyclic translation approach ruled out in Proposition 4.6. It does not classify more general graphs of finite domination number. No Lean formalization is claimed.

The search on 2026-12-27 used the original [arXiv:2103.11992](https://arxiv.org/abs/2103.11992), the final published article, exact title and author searches, queries for "3-star factorization" and "infinite complete graph", and public searches of Hexagon/aiXiv and the World Research State paper/answer index. No solution of this exact case was identified. This search cannot guarantee priority; the argument should receive independent expert review before publication.


The Hexagon public catalog was also searched directly for `3-star factorization`, `2103.11992`, and `infinite complete graph` on 27 December 2026; each returned zero matches. This is not a guarantee of priority. The proof was independently AI-reviewed against the published statement, and has not been human-refereed.
