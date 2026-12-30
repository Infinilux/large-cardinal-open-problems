# Connected chordal counterexample to sequential Cohen–Macaulayness of whisker matching-free complexes

Source: Ghosh–Selvaraja, [arXiv:2603.02824v3](https://arxiv.org/abs/2603.02824), Question 7.8. Negative answer to the proposed equivalence, over every field.

Take H with two triangles A={a,b,c} and B={d,e,f} and exactly one extra edge ad joining them. It is connected and chordal: the bridge belongs to no cycle and all cycles lie inside triangles. Set n=6 and q=4. Let W(H) be the whisker graph obtained by attaching one pendant y_v to each original vertex x_v. The matching-free complex MF^4(W(H)) consists of sets inducing no matching of size four.

The set F of all six original vertices is a face (a graph on six vertices cannot have a four-edge matching). Its link consists of subsets T of pendant vertices such that the graph induced by F plus those pendants has matching number at most 3. Identifying pendants with their original vertices, its matching number is exactly

    |T| + ν(H-T).

The lower bound is realized by all available pendant edges together with an optimum matching on H-T. For the upper bound an arbitrary matching uses at most |T| edges touching a vertex of T (including pendants), with all remaining edges in H-T. Thus the link is the complex of sets T with |T|+ν(H-T)<=3.

All singletons are faces because the residual graph has five vertices, matching number at most two. For a two-element T, if one vertex is in each triangle the remaining graph contains two disjoint edges, so the cost is at least four. If both vertices are in A, then the residual consists of B and one A vertex. Its matching number is one exactly when the surviving A vertex is b or c (then it is isolated); if a survives, edges ad and ef form a size-two matching. Thus the only allowed pairs in A are {a,b} and {a,c}. Symmetrically the only pairs in B are {d,e} and {d,f}. For a three-element T the residual contains three vertices, two in the same triangle and hence adjacent, so the cost is at least four. Larger T also impossible.

The link is therefore the disjoint union of two three-vertex paths. It is pure one-dimensional and disconnected, so its reduced degree-zero homology is nonzero over every field and it is not Cohen–Macaulay by Reisner's criterion. A pure sequentially Cohen–Macaulay complex is Cohen–Macaulay, and links of sequentially Cohen–Macaulay complexes are sequentially Cohen–Macaulay (source Lemmas 2.7 and 2.9). The link obstruction proves MF^4(W(H)) is not sequentially Cohen–Macaulay. This is contrary to Question 7.8's prediction for chordal H, which has shortest hole length infinity, with 1<=4<6.

The even simpler disconnected example H=K3 disjoint union K3 has link equal to the disjoint union of two triangle boundary circles. The connected bridge example establishes the stronger counterexample. The necessary direction excluding holes from the source remains valid; this only disproves sufficiency and the claimed equivalence. A replacement classification remains open.
