# Order-five open convex covers of real trees

Source: Xing-Yu Hu, *Weak choice and diameter thresholds for minimal subcovers in real trees*, arXiv:2612.11815, in particular Lemmas 6, 7, 10, Proposition 12, the rooted-layer argument on PDF page 11, and the concluding classification on PDF page 43. The paper states the point-finite diameter classification through order four; we record its direct extension to the all-open order-five case. This is a new derived extension of the stated range, not a claim that the author posed it as a separately numbered open problem.

## Theorem (ZF)

Fix r>0 and D>2r. The following are equivalent over ZF:

1. AC≤4 (equivalently AC2 and AC3).
2. Every family of nonempty open geodesically convex subsets of a real tree, with connected union and cover order at most five, has an inclusion-minimal subfamily with the same union.
3. Every cover of a real tree of diameter at most D by open balls of radii at least r and cover order at most five has a minimal subcover, with no local finiteness assumption.

One can restrict (3) to complete real trees and balls of radius exactly r.

## Proof

For (1)→(2), suppose the family is nonempty and form its intersection graph G. Its vertices are the members of the family, with adjacency meaning nonempty intersection. The union is connected and the sets are open, so G is connected: otherwise unions of two nonempty collections of components would partition the union into disjoint relatively open sets. By Lemma 7 the graph is chordal and has no clique of six vertices.

Choose one vertex as root; this is one choice in an existential proof, not a choice from an arbitrary family. For n≥0 let L_n be its graph-distance layer. For every positive n the graph induced by L_n has clique number at most four. To see this in ZF, if a finite clique of five vertices were present in L_n, choose one shortest root path for each of its five vertices (finite choice in ZF). The subgraph induced by the finite union of those paths and the clique is chordal, has the same distances from the root at those vertices, and has clique number at most five. The finite rooted-layer clique decrease (reference [60], Lemma 7, used already on page 11 of Hu) prohibits a five-clique at positive distance, a contradiction.

The disjoint union of the graphs induced on all positive layers is therefore chordal and K5-free. Lemma 10 of Hu, under AC2∧AC3, color this union with four colors. It is essential to apply the lemma to the whole disjoint union at once, rather than independently choosing colorings for countably many layers.

Use two disjoint palettes of four colors to give each vertex the pair consisting of distance parity and its layer color; give the root any color in the even palette. Any edge joins two vertices of equal distance or of distances differing by one. Equal-distance edges are properly colored by the chosen four-coloring, and unequal-distance edges have distinct parities. Hence G admits an eight-coloring, and the original family partitions into finitely many pairwise-disjoint subfamilies.

The order bound implies point-finiteness. Lemma 6 applied to this partition gives an inclusion-minimal subfamily with the same union. The empty family case is immediate.

(2)→(3) follows from convexity of open balls on real trees and connectedness of the tree. Conversely (3) implies the locally finite equal-radius special case on complete trees. Proposition 12 with m=5 and ε=D/r−2 then implies AC≤4. Hu observes that AC≤4 and AC2∧AC3 are equivalent in ZF, so this closes the equivalence.

This extends precisely the all-open row from m≤4 to m=5. The proof does not establish the all-closed or mixed order-five row, nor the m≥6 case, which would need new coloring or geometric arguments. There is no new Lean formalization.
