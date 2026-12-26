# Sharp hypercube edge-bootstrap thresholds for paths and a class of caterpillars

**Candidate complete subclass result, not yet refereed.** Zakharov–Zhu–Zhukovskii, [Graph bootstrap percolation on the hypercube, Question 6.1](https://arxiv.org/pdf/2612.40963#page=13), ask for the critical probability for fixed F with minimum degree one. We establish exact asymptotic constants and a limiting probability window for every path with at least three edges and for the following class of caterpillar trees: their nonleaf vertices form a path of h≥2 vertices, each of those vertices has at least one leaf neighbor, and one end of that path has exactly one leaf neighbor. These are full results for the indicated subclasses, not an answer for arbitrary minimum-degree-one F.

Let m=|E(F)|≥3, a=|Aut(F)| and s the number of edges of F neither endpoint of which is a leaf (the core-path length h−1 for the caterpillars). For paths s=m−2 and a=2. We prove that for fixed x>0,
     
    p = x·2^{−n/(m−1)} n^{−m/(m−1)}
    ⇒ Pr(percolation) → 1−exp(−s x^{m−1}/a).

In particular the usual critical probability at probability 1/2 satisfies

    p_c(Q_n,F) ~ (a log(2)/s)^{1/(m−1)} 2^{−n/(m−1)} n^{−m/(m−1)}.

For clarity, the rule is edge bootstrap: an edge can become active whenever its addition completes a copy of F with every other edge active. Copies are not required to be induced. Initially all edges are independent Bernoulli(p).

## 1. Paths: deterministic propagation

For n≥2m, any copy of F with all but one edge active allows the missing edge to activate. From the endpoint of this now active m-edge simple path, choose at least m coordinate axes not used by the path; the corresponding fresh subcube C intersects the old path only at that endpoint.

Along any monotone path of C starting there, append the edges one at a time to the old path, each time completing an m-edge segment with its preceding m−1 edges active. Because the new path uses distinct fresh coordinates, it is simple and disjoint from the old path except at its join point. This proves activation of every edge in C: traverse a monotone path to the endpoint of the desired edge closer to the initial point, then use the edge's unused axis. Now expand along a new coordinate into a parallel copy C'. For each cross edge xx', a simple path of length m−1 in C ending at x together with xx' activates that edge. For an internal edge x'y' of C', use a simple (m−2)-edge path in C ending at x, the now active xx', and the target x'y'. These form a simple m-edge path because x',y' are outside C. This fills C' and the expanded subcube. Iterate through the remaining coordinates to activate all of Q_n.

Conversely, the first activation of any new edge requires an initially active F−e copy. If every edge was already active, such a witness also exists. Therefore for all sufficiently large n, percolation is equivalent to the presence of one such initial witness.

## 2. Caterpillars: deterministic propagation

Let S be the h core vertices in a completed copy of F, and V its entire vertex set. Say initially that a core vertex is *externally saturated* if all its incident edges to vertices outside S are active. All other uses of saturated will mean all incident edges active.

We can make each x∈S externally saturated. First activate every edge from x to a vertex outside V by replacing one of its original leaf neighbors with that fresh neighbor in the copy of F. Such a leaf replacement leaves all other edges active. This works for every core vertex since each has at least one leaf. Next for any target edge xt with t outside S but possibly in V, put t in the chosen leaf slot at x, and choose every other leaf anew at an appropriate core vertex, outside V, using the edges just activated. To choose all required leaf endpoints distinct and outside the core and t, a greedy choice works for n larger than twice |V(F)|+1: each vertex has n neighbors and only a bounded number of choices are forbidden. These active edges and the original core path provide all edges other than xt, so xt activates. Edges between core vertices that are not on the core path need not yet be active (the proof does not assume original embedding uses distinct axes).

Choose an orientation of the core path so that the distinguished degree-two end (exactly one leaf) is last. Suppose we have h−1 distinct path vertices with active path edges, each either in the initial core S (externally saturated) or truly saturated outside S. Let z outside S be a new neighbor of the last vertex, not among these path vertices. The edge to z is already active by saturation toward outside S. We can make z truly saturated: for a target neighbor t in S, the edge to z is already active by the initial exterior saturation; for t equal to any chosen path vertex the edge is also already active. For any remaining target t, embed the core path ending at z and assign t as the unique leaf at z. Choose all other leaves greedily outside S and outside the selected core vertices and t, using active edges of the h−1 old vertices. Because only a fixed number of vertices is forbidden, n sufficiently large guarantees the choices. Then all edges except zt are active, so zt becomes active.

Choose h+1 or more fresh axes not used by the initial core path, and take a subcube on those axes at its terminal vertex. The subcube meets S only at that vertex, because all other core vertices differ in some used axis. Starting from the final h−1 vertices of the initial core path, slide the path of h−1 vertices along monotone fresh-coordinate paths, making each newly appended point outside S truly saturated by the preceding construction. This makes all noninitial points of this subcube truly saturated. Fix one fresh coordinate to its flipped value to obtain a subcube of dimension at least h, disjoint from S, all of whose vertices are truly saturated.

Expand this subcube along one new axis: for every new point z opposite an old point y, choose an (h−1)-vertex simple path of old points ending at y, and append z. All old points are truly saturated, so the preceding leaf-selection proof works without any restriction involving S. Thus every new point becomes truly saturated. Repeating the expansion establishes saturation of the whole cube. Exactly as in the path case, this proves equivalence of percolation and an initially active F−e witness for all sufficiently large n, for *every* embedding of F (including embeddings using repeated axes).

## 3. Counting witnesses and the probability window

This part applies to both tree families. Count witnesses as distinct subsets of m−1 initially required edges. The main witnesses are obtained by embedding F using m distinct coordinate axes, then deleting an internal edge (neither endpoint is a leaf). There are 2^n (n)_m/a embeddings as unlabelled subgraphs: choose the image of one fixed labelled tree root and assign distinct axes to the m labelled edges; the vertices are uniquely determined along tree paths, and distinctness of axes guarantees injectivity. Divide by the automorphism number a. There are s internal edges to delete.

These main descriptions are unique at the level of the support, apart from the automorphism quotient already accounted for. Indeed deleting an internal edge gives two components each containing edges. For any pair of vertices in opposite components their Hamming distance equals the length of the original tree path joining them, since no axis is repeated. Hence the only hypercube edge between the two components is exactly the deleted edge. It can be recovered from the m−1 remaining edge support, and thus uniquely recovers the original unlabelled F and the deleted edge. The number of main witnesses is therefore
     
    M = s·2^n (n)_m/a.

All other witnesses have cardinality O(2^n n^{m−1}): tree embeddings with an axis repeated have at most m−1 distinct axes; deleting a leaf edge leaves only an (m−1)-edge tree, and the unused isolated leaf is not part of the required edge support, so count that smaller embedded tree directly. These bounds can overcount but suffice. At the specified scale for p, their expected number is O(2^n n^{m−1}p^{m−1})=O(1/n), so they occur with probability tending to zero.

For each distinct main support, its activation event is that every one of its m−1 edges is initially active; the expected sum of indicators tends to
     
    μ = (s/a)x^{m−1}.

Events with edge-disjoint supports are independent. A fixed main support has at most O(n^{m−1}) other main supports sharing any one of its edges: for an overlapping edge choose its position in the abstract tree (a bounded number of options), one of its orientations, and assign axes to the other m−1 edges; this determines the root placement. Any two *distinct* supports have a union of at least m edges, so their joint probability is at most p^m. Consequently the sum of joint probabilities for dependent distinct pairs is at most
     
    O(2^n n^m · n^{m−1} p^m) = o(1)

(the residual exponential factor is 2^{−n/(m−1)}). Also the sum of squared single-event probabilities is o(1). Standard Janson bounds, or the dependency-graph Poisson approximation, now give probability of no main witness tending to exp(−μ). For example the lower bound follows from independent-edge positive association applied to the decreasing no-witness events, giving the product of their complement probabilities tending to exp(−μ), and Janson's upper bound applies with the above joint-event sum tending to zero. Adding the negligible nonmain witnesses and the deterministic propagation equivalence proves the asserted probability limit.

For the critical probability, plug constants x strictly on either side of (a log 2/s)^{1/(m−1)} and use monotonicity in p, then squeeze. In particular for any path with m≥3 edges the leading constant is (2 log 2/(m−2))^{1/(m−1)}. For a double star with r≥2 leaves at one end of its core edge and one leaf at the other, m=r+2, s=1 and a=r!, giving leading constant (r! log 2)^{1/(r+1)}.

## Status

The entire infinite sequence of cubes is handled by deterministic propagation and probability estimates, not numerical enumeration. The original question for general F with minimum degree one remains open. The paper's known star results are not claimed here. Actual WRS research/answer indexes, TruReTuring, Transoperability, aiXiv, IIS, Luminary and targeted literature searches found no match to this exact path or caterpillar threshold result; incomplete indexing prevents an absolute novelty claim.
