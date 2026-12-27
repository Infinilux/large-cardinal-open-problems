# Disconnected diagonal Ramsey pairs in maximal planar graphs

**Source.** Adriana Baldacchino, Yair Caro and Xandru Mifsud, [Ramsey properties of maximal (outer)planar graphs, arXiv:2609.05268v1](https://arxiv.org/html/2609.05268v1#S5), Problem 2. This asks for all disconnected planar graphs \(H\) such that every two-coloring of the edges of every sufficiently large maximal planar graph contains a monochromatic copy of \(H\). We solve that classification. Copies are ordinary subgraphs, not necessarily induced. The source's Theorems 2, 11, 12 and Remark 5 provide the connected and linear-forest cases; the additional cases and obstructions below complete the disconnected case.

## Classification

Let \(H^\circ\) be obtained from \(H\) by deleting its isolated vertices. Then the pair \(\{H,H\}\) is unavoidable in the source's strong sense if and only if one of the following holds:
- \(H^\circ\) is a subgraph of \(P_5\sqcup tK_2\) for some nonnegative integer \(t\);
- \(H^\circ\cong K_{1,3}\) or \(K_{1,3}\sqcup K_2\);
- \(H^\circ\cong S_{2,1,1}\), the five-vertex tree consisting of three arms of lengths 2, 1 and 1 from a common center.

This includes edgeless graphs and allows arbitrarily many isolated vertices in \(H\). For large host order these isolated vertices can always be realized by unused vertices, regardless of additional host edges.

## Proof of sufficiency

For the first family, the source's Theorem 11 gives unavoidability for \(P_5\sqcup tK_2\), and Remark 5 gives closure under subgraphs. The source's Theorem 12 gives the fork \(S_{2,1,1}\), and in particular the star \(K_{1,3}\).

It remains to show that \(Q=K_{1,3}\sqcup K_2\) is unavoidable. We use an elementary extremal bound: **every \(n\)-vertex graph containing no \(Q\) has at most \(n\) edges if \(n\ge16\).** Indeed, if its maximum degree is at most 2, the degree sum gives at most \(n\) edges. If a vertex \(v\) has degree at least 5, every edge not incident with \(v\) could be put together with a star at \(v\) on three neighbors avoiding both endpoints of that edge, giving \(Q\). Thus all edges are incident with \(v\), and there are at most \(n-1\). In the remaining case the maximum degree is 3 or 4. Choose a four-vertex star. Every edge must meet its vertex set, since a disjoint edge would form \(Q\). Each of its four vertices has degree at most 4, so the graph has at most 16 edges, at most \(n\).

Now a maximal planar graph on \(n\ge16\) vertices has \(3n-6>2n\) edges. If neither color contained \(Q\), each color graph would have at most \(n\) edges by the bound, a contradiction. Hence \(Q\) is unavoidable.

## Proof of necessity

If any connected component of \(H^\circ\) is not itself unavoidable, then \(H\) is avoidable, by monotonicity. The source's Theorem 2 leaves only connected trees on at most four vertices, \(P_5\), and the fork. The nontrivial possibilities are therefore \(K_2,P_3,P_4,K_{1,3},P_5,S_{2,1,1}\).

We need three obstructions. Each is a family of arbitrarily large maximal planar graphs equipped with a two-edge-coloring avoiding the indicated monochromatic configuration.

**Obstruction A: two components of order at least three.** Take \(K_2\vee P_m\), with adjacent hubs \(a,b\). It is a planar triangulation: start from a triangle \(a,b,v_1\) and repeatedly insert \(v_{j+1}\) into the face \(a,b,v_j\), adding its three incident edges. Color all edges from \(a\) to path vertices red, all from \(b\) blue, color \(ab\) arbitrarily, and alternate red/blue along the path. After deletion of \(a\), the red graph has maximum degree at most 1; after deletion of \(b\), the blue graph likewise has maximum degree at most 1. Thus any connected monochromatic subgraph on at least three vertices has to contain the corresponding hub. No color has two vertex-disjoint such subgraphs. This rules out every \(H^\circ\) with at least two components of order at least three.

**Obstruction B: a claw with at least two additional edges.** Take the suspension of the cycle \(C_m\), with two nonadjacent hubs \(a,b\), where \(m\ge4\). Embed the cycle as an equator and one hub on each side, obtaining a maximal planar graph. Color every hub-to-cycle edge red and the cycle edges blue. The red graph is \(K_{2,m}\); the blue graph has maximum degree 2. Any red claw has its center at a hub, because the cycle vertices have red degree 2. The claw consumes one hub, leaving at most one hub to support disjoint red edges. Consequently neither color can contain \(K_{1,3}\sqcup 2K_2\).

**Obstruction C: a fork with any additional edge.** Use the same colored suspension. A red fork must have its degree-three vertex at a hub, its three neighbors on the cycle, and the vertex at the tip of the length-two arm at the other hub, because that arm alternates the parts of \(K_{2,m}\). Both hubs are used. There cannot be a disjoint red edge; the blue graph has no fork because it has maximum degree 2. Thus \(S_{2,1,1}\sqcup K_2\) is avoidable.

By A, at most one component can have order at least three. If there is none, or if the unique such component is a path, then all components are subgraphs of \(P_5\sqcup tK_2\) for some \(t\), as required. If the component is a claw, B leaves at most one additional \(K_2\); if it is a fork, C leaves none. This exhausts the source's connected list and proves necessity. \(\square\)

## Scope and priority check

This is a full answer to Problem 2, not a solution to the more general off-diagonal Problem 3. The original paper proves all the connected and linear-forest affirmative cases, and these are used with attribution; the new classification rests on the claw with a disjoint edge and the three obstruction constructions. The public WRS paper and answer indices contain WRS-P000483 for this paper's different Problem 1, but no direct answer to Problem 2 was identified. The detailed TruReTuring open-problems catalog likewise had no matching source ID or question. Public searches were bounded and external peer review remains pending.
