# Contraction, optimal partitions, and subgraphs of edge-colored graphs

Source: Anders–Foster-Greenwood–Garcia–Krawzik, [The wild number of an edge-colored graph](https://arxiv.org/abs/2508.06711), Questions 7.6, 7.7, 7.9. Paper proofs, external review pending.

We fix a nonempty palette C on a finite connected graph. An edge chosen wild becomes available to every color. For a wild set W the graph of each color together with W must be connected on all vertices. Denote the smallest size by w(G). Keep parallel edges and the original palette in contractions; loops may be discarded as they do not help connectivity.

## Q7.6 and Q7.7: exact edge criteria

The printed Q7.6 has an impossible chain of equalities ending with w(G)-1. The natural corrected question is when contraction decreases the wild number by one. For any nonloop edge e,

    w(G)-1 <= w(G/e) <= w(G),

and the least wild-set size subject to including e is exactly 1+w(G/e). Indeed any wild set in G projects to a wild set in the quotient (discarding loops and duplicate images); conversely a wild set in the quotient lifts to one in G by adding e. For the constrained equality, a set including e projects with at least one less edge, while lifting an optimal quotient set gives equality. Thus the decrement occurs iff e belongs to at least one optimal wild set.

Here is a graph-only characterization of all forced, possible, and forbidden edges which does not require knowing any optimal wild set. Call a partition P of V admissible when its blocks induce connected subgraphs and for every color and every nonempty proper union of blocks, a color edge crosses that union. For a one-block partition the second condition is vacuous. Let b be the maximum number of blocks of such a partition. Then

    w(G)=|V|-b.

Any minimal wild set is a forest: an edge on a wild cycle can be removed without changing the connected components available to any color. Its components form an admissible partition, so its size is n-|P|. Conversely for each admissible partition, an arbitrary spanning tree in every block yields a wild set by contracting these trees; the crossing condition is exactly connectivity of each color on the contracted blocks. Hence all optimal wild sets are exactly these tree unions for partitions of maximum block count.

For a nonloop edge uv:

* It belongs to some optimum iff u,v lie in the same block of at least one maximum admissible partition.
* It belongs to every optimum iff for every maximum admissible partition they lie in the same block and the edge is a bridge in the graph induced by that block.
* It belongs to no optimum iff every maximum admissible partition separates u and v.

Here we use the elementary fact that any nonloop edge of a connected graph extends to a spanning tree, while it belongs to every spanning tree exactly when it is a bridge. Loops belong to no optimum. The first criterion also characterizes the contraction decrement purely via colored cuts and connected blocks. This is an exact structural characterization, not a claim of polynomial time.

## Q7.9: sharp general comparison

For a connected subgraph H of G with a fixed common palette C,

    0 <= w_C(G) <= w_C(H)+|V(G) minus V(H)|.

Construct a spanning forest rooted at all vertices of H, adding exactly one edge for every external vertex along a multi-source breadth-first forest; wild-color these edges and an optimal wild set of H. Every vertex can reach H in every color. If at least two colors are present, attaching ordinary leaves to H attains the upper bound because each new bridge necessarily belongs to every wild set.

There is no positive lower bound in terms of w_C(H), even with H induced and only four additional vertices. Take any connected red-blue graph H of arbitrarily large wild number (e.g. a two-colored path). Add vertices a,b,c,d; join a by red and b by blue to every vertex of H. Color the six edges of the new K4 red on ab,bc,cd and blue on ac,ad,bd. Both color graphs on G are connected, so w_C(G)=0. This realizes the lower bound with arbitrarily large w_C(H).

When the palette is defined afresh from each graph, the upper bound may fail even without adding vertices: let H be a red spanning path on n>=3 vertices, and add a blue nonpath edge to obtain G. Then w(H)=0 while blue connectivity requires at least n-2 wild edges in G. The fixed-palette condition therefore matters. These statements describe sharp universal bounds and their failure under palette change; they do not assert monotonicity for special additional hypotheses.
