# Minimum isometric-universal graph for two outerplanar graphs is NP-complete

**Source.** Baucher–Dross–Gavoille, *Isometric-Universal Graphs for Trees*, MFCS 2025, [§4, second open question](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.16/LIPIcs.MFCS.2025.16.html#sec-4), [DOI](https://doi.org/10.4230/LIPIcs.MFCS.2025.16). The paper asks the complexity for two outerplanar graphs or two graphs of bounded treewidth. We show the decision problem is NP-complete even when both inputs are connected outerplanar graphs of diameter two and pathwidth at most two. This covers both requested classes (with width bound two).

Given two input graphs A,B and an integer K, the decision problem is whether some host graph on at most K vertices contains isometric copies of both.

**Proof.** Reduce from strongly NP-complete 3-PARTITION: positive integers a_1,…,a_{3m} and b satisfying Σ a_i=mb and b/4<a_i<b/2. Multiply all numbers by a fixed constant if necessary to guarantee each a_i≥2 and Σ(a_i−1)>3; this does not change the answer. Write P_s for the path on s vertices. Let

    F = disjoint union of P_{a_i−1}, i=1,…,3m,
    H = disjoint union of m copies of P_{b−1}.

Add one new hub adjacent to every existing vertex of F to form A, and likewise from H to form B. Both are outerplanar: place the hub and the paths successively on the boundary of a disk, with each path's vertices consecutive and all hub edges forming a noncrossing fan. Their pathwidth is at most two, using successive bags consisting of the hub and the endpoints of each path edge (single-vertex paths use a hub-plus-vertex bag), concatenated by component. Both have diameter two. We have |A|=1+mb−3m<1+mb−m=|B|. Set K=|B|.

If a common isometric host has at most K vertices, its copy of B occupies all vertices. Isometry at distance one preserves edges and nonedges, so the host is exactly B up to isomorphism. Thus the answer is yes iff A embeds isometrically in B. On graphs of diameter at most two any induced embedding of these connected diameter-two graphs is isometric: adjacent vertices have distance one and nonadjacent distinct ones have distance two both in A and B.

The hub of A has degree >3, whereas all nonhub vertices of B have degree ≤3. Therefore any induced embedding sends hub to hub. What remains is precisely an induced embedding F→H. Each item path must be embedded as a consecutive segment of one bin path, and consecutive item segments in a bin need at least one unoccupied separator vertex, to avoid an intercomponent edge. A bin containing a nonempty set I of items thus requires

    Σ_{i∈I}(a_i−1)+(|I|−1) ≤ b−1,

equivalently Σ_{i∈I}a_i≤b. An empty bin also satisfies the latter inequality. Since total item size is mb across m bins, each bin has item sum b, and the strict b/4<a_i<b/2 inequalities force exactly three items per bin. Thus an embedding implies a 3-partition. Conversely a 3-partition supplies the required consecutive segments separated by one vertex in each bin. The sizes are polynomial by strong NP-completeness. This proves hardness.

Membership in NP follows by guessing a host with ≤K vertices and two injections, then checking all pairwise distances by polynomial-time graph shortest path computations. If K is encoded in binary and exceeds the sum of input sizes, the disjoint union already works, so certificates need only have polynomial size. Hence NP-complete. ∎

## Source and priority

The MFCS 2025 official publication §4 contains the exact question. The related hardness of induced subgraph isomorphism on linear forests is already known (Heggernes–van't Hof–Meister–Villanger, TCS 562 (2015), [DOI](https://doi.org/10.1016/j.tcs.2014.10.002)); we credit that connection, and give the explicit 3-PARTITION construction for self-containment. The hub converts this induced embedding obstruction to the requested isometric host problem with width two and diameter two. Actual WRS paper/answer data returned WRS-P007830 (the first arboricity question of this same paper) and WRS-P007829 (its local k-threshold question), which are prior answers and are excluded from this new count. No matching answer to the second complexity question was found in searches of WRS, TR, Transoperability, IIS, Diderot, math.distributed, AFTD and ordinary literature. External review pending.
