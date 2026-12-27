# Wild-matching Ramsey stability for graphs with a triangular 2-core

## 1. Source and result

N. Crawford, A. Dawkins, E. Heath, O. Henderschedt and C. Schwieder, *Wild-matching Ramsey numbers*, [arXiv:2612.40025v1](https://arxiv.org/abs/2612.40025), December 2026, propose the following (Conjecture 2.2) for every fixed connected graph \(G\) with at least one edge, other than \(P_2,P_3,P_4\):
\[
r_M(G;k)=r(G;k)^{1+o(1)}
\qquad(k\to\infty).
\tag{1}
\]
Here \(r(G;k)\) is the ordinary \(k\)-color Ramsey number and \(r_M(G;k)\) its variant with a maximum matching declared wild, so that its edges may be used as if they had any color. Copies are subgraphs, not necessarily induced subgraphs. The source's Theorem 2.5 proves the conjecture when \(r(G;k)=k^{\alpha+o(1)}\) for a fixed \(\alpha>0\).

We prove (1) for a particular class with Ramsey numbers of at least exponential growth, thus outside that polynomial-growth result:

**Theorem 1.** Let \(G\) be a finite connected graph whose 2-core is a triangle, and let \(g=|V(G)|\). For every integer \(k\ge2\),
\[
 \frac{r(G;k)}{k(2k(g-1)+1)}
 \ \le\ r_M(G;k)\ \le\ r(G;k).
\tag{2}
\]
In particular, the Wild Matching Stability Conjecture is true for all such graphs, including \(G=K_3\) and every graph obtained from a triangle by attaching finite trees to its vertices. This is a complete proof for the indicated subclass, not a proof of the general conjecture.

We also give a comparison valid for any nonempty 2-core and a conditional/general-density extension for nonbipartite cores without matching cuts. The proof is elementary. Searches of the source's latest v1, public literature by exact title/identifier and keywords, the repository, the WRS index and publicly indexed Hexagon/Aixiv materials found no overlapping proof of this subclass. We do not make a claim of absolute priority.

## 2. A two-layer construction

**Lemma 2.** Let \(H\) be a connected nonbipartite graph such that deleting any matching of its edges leaves it connected. For every \(k\ge2\),
\[
r_M(H;k)\ \ge\ 2r(H;k-1)-1.
\tag{3}
\]
The same lower bound holds for \(r_M(G;k)\) whenever \(H\) is a subgraph of \(G\).

**Proof.** Put \(m=r(H;k-1)-1\). By the definition of the ordinary Ramsey number there is a coloring
\(\alpha:E(K_m)\to\{1,\ldots,k-1\}\) with no monochromatic \(H\). Form a complete graph on
\[
 V=\{(x,a):x\in[m],\ a\in\{0,1\}\}.
\]
Declare the \(m\) edges \((x,0)(x,1)\) wild. They form a perfect matching. Color edges joining two distinct vertices in the same layer by their original color \(\alpha(xy)\), and give every remaining edge between the two layers the single extra color \(k\).

The graph of edges usable in color \(k\), including all wild edges, is bipartite (with the two layers as parts). Hence it has no copy of the nonbipartite graph \(H\).

For any old color \(i<k\), the graph of usable edges consists of two copies of the \(\alpha\)-color-\(i\) graph and the matching of wild edges between them. Suppose a copy of \(H\) exists in this graph. If it meets both layers, its edges crossing the layers form a matching and their deletion disconnects the copy, as there are vertices in both layers and no remaining edges between them. This contradicts the stated property of \(H\). Therefore the copy lies entirely within one layer, where it contradicts the choice of \(\alpha\).

The complete graph on \(2m\) vertices has thus been colored, with a wild maximum matching, without a monochromatic \(H\). It also contains no monochromatic \(G\) if \(H\subseteq G\). The lower bounds are \(r_M(H;k),r_M(G;k)\ge2m+1\), as claimed. \(\square\)

The deletion-of-matchings property is exactly the source paper's matching-immune property in §6. We use it here in a different two-layer multicolor construction. In particular \(K_3\) is matching immune, since a matching in a triangle has at most one edge, and is nonbipartite. For every graph \(G\) containing \(K_3\), Lemma 2 gives
\[
 r_M(G;k)\ \ge\ 2r(K_3;k-1)-1
 \qquad(k\ge2).
\tag{4}
\]

An explicit way to see the triangle case is that an old-color triangle using vertices in both layers would need two edges crossing the layers; those edges share a vertex and hence cannot both be matching edges.

## 3. Ordinary Ramsey growth and pruning the 2-core

The 2-core \(H\) of a finite graph is the subgraph left by repeatedly deleting vertices of current degree less than 2 until no such vertex remains. It is independent of the deletion order. Indeed, every subgraph of minimum degree at least 2 is untouched by leaf or isolated-vertex deletion, and the residual graph has minimum degree at least 2. For connected \(G\) and nonempty \(H\), the intermediate graphs remain connected, since deleting a leaf from a connected graph with more than one vertex preserves connectivity. Each removed vertex can thus be put back in reverse order by attaching it at exactly one vertex already present. In particular a connected graph with 2-core \(K_3\) is precisely a triangle with trees attached at some of its vertices.

**Lemma 3 (core comparison).** Let \(G\) be a fixed finite connected graph of order \(g\), with nonempty 2-core \(H\). Then for every \(k\ge1\),
\[
 r(H;k)\ \le\ r(G;k)\
 \le\ \bigl(2k(g-1)+1\bigr)(r(H;k)-1)+1.
\tag{5}
\]

**Proof.** The left inequality is immediate from \(H\subseteq G\).

For the right inequality suppose that an edge-coloring of a complete graph \(K_N\) with colors \(1,\ldots,k\) has no monochromatic \(G\). Write \(F_i\) for the spanning graph of its color-\(i\) edges. In each \(F_i\), repeatedly delete a vertex whose current degree is at most \(g-1\), together with all its remaining incident edges, and call the residual graph \(F_i^\ast\).

If \(F_i^\ast\) is nonempty, it has minimum degree at least \(g\). It has no copy of \(H\): otherwise put back the vertices of \(G\setminus H\) in the reverse 2-core deletion order. At each step the parent of the vertex to be added is already embedded in \(F_i^\ast\); its degree is at least \(g\), and fewer than \(g\) vertices are already used. Hence an unused adjacent vertex can be chosen. This produces a copy of \(G\) in color \(i\), a contradiction. Extra edges among selected vertices cause no problem because the Ramsey copies in the question are not required to be induced.

Let \(B_i\) be the graph on the original vertex set of all color-\(i\) edges deleted in its pruning. Orient each such edge from its endpoint that was deleted first to its other endpoint. Every vertex has outdegree at most \(g-1\) in this orientation: those edges were precisely its edges to vertices still present when it was deleted. A vertex never deleted has zero outgoing edges. Edges in the different \(B_i\)'s are disjoint because edges of the initial complete graph have only one color. Their union \(B\) can therefore be oriented with maximum outdegree at most \(k(g-1)\), by retaining each component orientation.

This implies that every nonempty induced subgraph of \(B\) has at most \(k(g-1)\) times as many edges as vertices, and thus has average degree at most \(2k(g-1)\). It contains a vertex of degree at most \(2k(g-1)\). In particular \(B\) is \(2k(g-1)\)-degenerate, so a greedy coloring in reverse vertex-deletion order properly colors \(B\) using at most
\[
 D=2k(g-1)+1
\]
vertex colors. Its largest color class \(X\) is independent in \(B\) and has cardinality at least \(N/D\).

Every edge of the original \(K_N\) between two vertices of \(X\) belongs to the residual graph \(F_i^\ast\) of its own original color \(i\), since otherwise it would belong to the union \(B\). Consequently the original \(k\)-edge-coloring restricted to \(X\) contains no monochromatic \(H\). The definition of \(r(H;k)\) gives
\[
 \frac ND\le |X|\le r(H;k)-1.
\]
Every counterexample to the ordinary \(G\)-Ramsey condition consequently has at most \(D(r(H;k)-1)\) vertices. This proves (5). \(\square\)

This comparison is also a useful refinement of the proof approach in the source's Theorem 2.5: the source peels leaves and allows additional colors for the removed edges. Lemma 3 instead removes a small proportion of vertices via one independent-set selection, retaining exactly the same number \(k\) of colors.

## 4. The triangular core: proof of Theorem 1

Write \(R_k=r(K_3;k)\). Two elementary bounds will be used.

First, on the \(2^k\) binary strings of length \(k\), color each pair of distinct strings by the first coordinate at which they differ. In each color all edges join strings with opposite bits at that coordinate, so every individual color class is bipartite and contains no triangle. This gives
\[
 R_k\ge2^k+1.
\tag{6}
\]

Second, for \(k\ge2\),
\[
 R_k\ \le\ k(R_{k-1}-1)+2.
\tag{7}
\]
Indeed, in any \(k\)-coloring of a complete graph on \(k(R_{k-1}-1)+2\) vertices, choose one vertex. Among its \(k(R_{k-1}-1)+1\) incident edges some color \(i\) occurs at least \(R_{k-1}\) times. An edge of color \(i\) among these neighbors would give an \(i\)-triangle with the chosen vertex. If there is no such edge, those neighbors carry a coloring by the other \(k-1\) colors and must contain a monochromatic triangle by the definition of \(R_{k-1}\). This proves (7).

Now \(G\) has 2-core \(K_3\), so by (4) and (7),
\[
\begin{split}
 r_M(G;k)&\ge 2(R_{k-1}-1)+1\\
          &\ge 2(R_k-2)/k+1\\
          &\ge R_k/k,
\end{split}
\tag{8}
\]
where the last inequality follows from \(R_k+k\ge4\), certainly true by (6). Lemma 3 gives
\[
 r(G;k)\le (2k(g-1)+1)R_k.
\]
Combining this with (8) proves the lower bound in (2). The upper bound \(r_M(G;k)\le r(G;k)\) follows because every coloring with wild edges can be completed to an ordinary coloring by assigning them arbitrary colors; any monochromatic copy in the completion is usable in the wild coloring as well.

Finally \(r(G;k)\ge R_k\ge2^k+1\), so \(\log r(G;k)\ge k\log 2\). Inequality (2) yields
\[
 1-\frac{\log(k(2k(g-1)+1))}{\log r(G;k)}
 \le \frac{\log r_M(G;k)}{\log r(G;k)}
 \le 1.
\]
For fixed \(G\) the subtracted term is \(O_G((\log k)/k)=o(1)\), proving (1). \(\square\)

## 5. Extensions: other nonbipartite, matching-immune cores

For any finite connected graph \(G\) whose nonempty 2-core \(H\) is nonbipartite and matching immune, the same two lemmas imply
\[
 2r(H;k-1)-1
 \ \le\ r_M(G;k)
 \ \le\ r(G;k)
 \ \le\ (2k(g-1)+1)\,r(H;k)
 \qquad(k\ge2).
\tag{9}
\]
This gives the following conditional extension, without imposing polynomial Ramsey growth.

**Corollary 4.** In this class, if
\[
 \frac{\log r(H;k-1)}{\log r(H;k)}\longrightarrow1,
\tag{10}
\]
then \(G\) satisfies the full stability assertion (1).

**Proof.** Because \(H\) is nonbipartite, the binary-string coloring in (6) contains no monochromatic \(H\) either, so \(r(H;k)\ge2^k+1\). In particular the factor \(2k(g-1)+1\) in (9) contributes \(o(\log r(H;k))\) to the logarithms. Also \(2r(H;k-1)-1\ge r(H;k-1)\). Taking logarithms in (9) gives the result under (10). \(\square\)

Even without (10), there are relatively few potentially exceptional color counts:

**Corollary 5.** For fixed \(G,H\) as in Corollary 4 and any \(\varepsilon>0\), the number of integers \(2\le k\le K\) such that
\[
 \log r_M(G;k)<(1-\varepsilon)\log r(G;k)
\tag{11}
\]
is \(O_{G,H,\varepsilon}(\log K)\). In particular, the logarithmic ratio in (1) converges to 1 in natural density for this class.

**Proof.** Trivially there are no exceptions if \(\varepsilon\ge1\); assume \(0<\varepsilon<1\). Put \(a_k=\log r(H;k)\). It is positive and nondecreasing, \(a_k\ge k\log2\), and \(a_k=O_H(k\log k)\). For the last standard bound, write \(h=|V(H)|\). The ordinary \(k\)-color clique Ramsey number \(r(K_h;k)\) bounds \(r(H;k)\) from above. For completeness one can show \(r(K_h;k)\le k^{k(h-2)+3}\) for \(k\ge2\): greedily choose \(t=k(h-2)+2\) successive vertices, at each stage retaining a largest set of remaining neighbors of one color. Starting with \(k^{t+1}\) vertices ensures after \(j\) stages at least
\[
 \frac{k^{t+1}}{k^j}-\sum_{i=1}^j k^{-i}
\]
remain, so \(t\) vertices can be chosen. Each of the first \(t-1=k(h-2)+1\) vertices has all its edges to later chosen vertices in one color. At least \(h-1\) of these first vertices use the same color, and together with the last vertex they form a clique of size \(h\) in that color. This gives the required logarithmic bound.

By (9),
\[
 \frac{\log r_M(G;k)}{\log r(G;k)}
 \ge \frac{a_{k-1}}{a_k+\log(2k(g-1)+1)}.
\]
The second summand in the denominator is \(o(a_k)\). Therefore for all sufficiently large \(k\), if \(a_{k-1}\ge(1-\varepsilon/2)a_k\), the displayed ratio is at least \(1-\varepsilon\); equivalently, (11) requires \(a_{k-1}<(1-\varepsilon/2)a_k\).

For each such exception,
\[
 \log(a_k/a_{k-1})>-\log(1-\varepsilon/2)>0.
\]
All other terms of this form are nonnegative by monotonicity. Their total up to \(K\) telescopes:
\[
 \sum_{k=2}^K \log(a_k/a_{k-1})
 =\log(a_K/a_1)
 =O_H(\log K).
\]
The number of exceptions is consequently bounded by the stated quantity, including the finitely many small \(k\). \(\square\)

Corollary 5 does **not** eliminate every sparse sequence of exceptional color counts and is weaker than the full conjecture. Theorem 1 does eliminate them in the triangular-core case, via the specific recurrence (7). The general conjecture for other graphs and checking (10) in other superpolynomial cases remain open in this note.

## Reference

N. Crawford, A. Dawkins, E. Heath, O. Henderschedt and C. Schwieder, [Wild-matching Ramsey numbers](https://arxiv.org/abs/2612.40025), arXiv:2612.40025v1, December 2026. Conjecture 2.2, Theorem 2.5, and §6 (matching-immune graphs).
