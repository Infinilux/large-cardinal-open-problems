# Explicit set operations for the edge-set path characterization

Source: Chudnovsky–Nguyen–Scott–Seymour, *The vertex sets of subtrees of a tree*, Electronic Journal of Combinatorics 33(2) (2026), P2.7, https://doi.org/10.37236/14646; arXiv:2506.03603, paragraph on edge sets after Theorem 3.2. The authors give the criterion in terms of forbidden binary matroid minors and suggest that it should be possible to express it in terms of the sets themselves. We spell out such a finite criterion. This is an explicit reformulation of their matroid argument, not a claim of a new graphic-matroid recognition theorem.

Start with finite ground set W, separate nonbase labels z for the members S_z of the family, and retain those labels as distinct even if pivot operations create repeated subsets. All sets are represented as bit vectors on W (including an empty set if one occurs during operations). The following are permitted.

* **Delete a labelled subset:** erase S_z and its label.
* **Contract a ground element:** given x∈W, remove it from W and from every subset.
* **Exchange:** if x∈S_z, replace W by W'=(W\{x})∪{z}, and exchange the roles of the labels x and z. The new subset with label x is (S_z\{x})∪{z}. For each other existing subset T, replace it by T if x∉T, and by (T△S_z)∪{z} if x∈T. (The first case has no x, and the symmetric difference in the second cancels x.)

After any finite sequence of these operations, test for the following four exact configurations, allowing relabeling of the ground elements and the subset labels:

1. W={1,2,3}, subsets {1,2},{1,3},{2,3},{1,2,3}.
2. W={1,2,3,4}, subsets {1,2,4},{1,3,4},{2,3,4}.
3. W consists of the six edges of a four-vertex complete graph; the four subsets are the three edges incident to each of its four vertices.
4. W={11,12,21,22}, subsets W, {11,12}, {21,22}, {11,21}, {12,22}.

Then for nonempty original members there exists a tree with edge set W in which every S_z is the edge set of a path **if and only if** no sequence produces any of these four configurations. If one admits zero-edge paths, original empty members can just be retained as loops or ignored.

## Proof

Over GF(2) form the binary representation [I_W | A], with columns of A the indicator vectors of the labelled subsets. Removing a nonbasis column is the first operation; contracting a basis element removes that column and its corresponding row, exactly the second operation. Exchange is change of basis: the column of z is x plus the sum of basis elements in S_z\{x}, so expressing x and every other column in the new basis gives exactly the symmetric-difference formulas above.

Every matroid minor can be implemented by these operations. To delete a basis element which is not a coloop, exchange it with an appropriate nonbasis column first. A coloop can be contracted instead of deleted, with the same resulting matroid. To contract a nonbasis nonloop, exchange it with a basis element in its subset first. A loop can be deleted instead of contracted. This handles any deletion/contraction order. Conversely each listed operation is a minor operation or basis change.

The first template represents F_7 (all nonzero columns in dimension 3); the second represents its dual F_7*, by transposing A. The third is the dual of M(K_5): take the four edges of a spanning star in K_5 as the primal basis, and each of the six remaining edges has a fundamental path consisting of the two spokes to its endpoints. In the dual representation the six non-star edges form the basis, and each nonbasis column is the star of one vertex in the residual K_4. The fourth is the dual of M(K_{3,3}): take a double-star spanning tree with a central edge, two leaves attached at each end. Its four non-tree edges are indexed by the two possible leaves on each side. Their fundamental paths all contain the central edge and the two corresponding leaf edges. Transposing those incidences yields W and the two row and two column pairs.

Thus the forbidden configurations are precisely representations of the four excluded minors for a binary matroid being graphic, by Tutte's theorem. In applying a template test one is free to change basis within the minor by elementary exchanges, so any isomorphic forbidden minor can reach the displayed representation; its chosen primal template basis has some corresponding basis under a matroid isomorphism. Binary representations relative to a given basis are fixed by their fundamental circuits.

Finally, the equivalence between this binary matroid being graphic and the stipulated edge-set path representation is the argument of the source. For clarity, if a tree with edge set W exists, add one edge z between the endpoints of each S_z path; the fundamental circuit of z with respect to W has support S_z∪{z}, hence the resulting cycle matroid has the displayed binary representation. Conversely a graphic representation has W as spanning forest basis. Each S_z∪{z} is a fundamental circuit, so its W-edges are a path in that forest; identify vertices in separate forest components to combine them into a tree without changing the paths or edge labels. This proves the set-operation criterion.
