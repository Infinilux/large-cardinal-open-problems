# Full two-color conflict-free open-neighborhood coloring of planar graphs

**Source.** Hliněný–Málik, *Conflict-Free Coloring Planar Graphs with 4 Colors*, ESA 2026, [arXiv:2606.25988v3, §10](https://arxiv.org/html/2606.25988v3), [DOI](https://doi.org/10.4230/LIPIcs.ESA.2026.33), explicitly asks for the complexity for two or three colors. The source proves the full three-color case NP-hard, leaving the full two-color case. We prove the latter is NP-complete even for planar bipartite graphs of maximum degree five. For planar bipartite maximum degree at most four it is polynomial-time decidable.

Here a full CFON 2-coloring assigns one of two colors to every vertex, such that every nonisolated vertex has a color occurring exactly once among its neighbors. No properness requirement is imposed. The source's partial coloring problem differs.

## 1. A hard planar constraint language

Let R_j⊆{0,1}^j consist of tuples in which some Boolean value occurs exactly once: for j≥1 the allowed Hamming weights are 1 or j−1. Ordinary CSP(R_5) is NP-complete by Schaefer's dichotomy. It is neither 0-valid nor 1-valid. The AND of two distinct unit vectors has weight zero, their OR has weight two, the majority of three distinct unit vectors has weight zero and their ternary XOR has weight three, violating closure for Horn, dual Horn, bijunctive and affine relations respectively.

In the planar Boolean CSP dichotomy of Kazda–Kolmogorov–Rolínek, [*Even Delta-Matroids and the Complexity of Planar Boolean CSPs*](https://arxiv.org/html/1602.03124v6#S3), Theorems 4–5 (building on Dvořák–Kupec), for a self-complementary ordinary NP-hard language, a relation whose cyclic difference relation dR is not an even delta-matroid suffices for planar NP-hardness. The cyclic difference operation maps tuple x to (x_i XOR x_{i+1}) with indices cyclic.

The relation R_5 is self-complementary. The supports of dR_5 are precisely the five adjacent pairs in a 5-cycle, since each allowed tuple is a unit vector or its complement. This support family fails the symmetric exchange axiom: for X={1,2}, Y={3,4}, choose a=2; toggling a together with any b in X symmetric-difference Y gives either ∅,{1,3},{1,4}, or (if b=a) an impermissible singleton/no valid distinct exchange. None of the distinct exchanges is feasible. Thus planar CSP(R_5) is NP-hard by the cited theorem. Its planar ordered argument incidences can be viewed as a planar bipartite variable-constraint incidence graph; the relation itself is invariant under coordinate permutations.

## 2. Reduction to full CFON

Given the planar R_5 constraint instance, form the variable-constraint incidence graph and attach a private leaf to every variable vertex. If a variable occurs several times, first use the occurrence splitting described below to keep the graph simple.

If the graph has a full CFON 2-coloring, the colors on the variables meet each R_5 constraint: a degree-five constraint vertex sees exactly one occurrence of one color among its five variable neighbors.

Conversely, given a satisfying Boolean assignment, color the variable vertices accordingly, all constraint vertices 0, and all private leaves 1. Every constraint vertex then has a unique neighbor of one color by R_5. Every variable vertex has exactly one neighbor of color 1, its private leaf. Every leaf has a single neighbor. Thus the whole graph has a full CFON 2-coloring. The output is planar bipartite and the reduction is polynomial.

For the maximum-degree assertion, split a variable with d occurrences into d separate occurrence vertices arranged along the incident edge order inside a small disk in the planar embedding. Join successive copies x_i,x_{i+1} by a fresh variable z_i and two R_2 constraints x_i≠z_i, z_i≠x_{i+1}. This enforces equality of the copies and can be drawn as a chain along the disk without intersecting other incidence edges. It also separates any repeated positions in a constraint, so the resulting incidence graph is simple. Each copy participates in one R_5 constraint and at most two R_2 constraints. Each intermediate z_i participates in two constraints. The same leaf construction realizes these R_2 constraints at degree-two vertices, and each variable has degree at most four after the private leaf is added. All constraint vertices have degree two or five. The output is therefore of maximum degree at most five. Membership in NP is immediate by verifying a coloring. This proves NP-completeness.

## 3. Sharp threshold in the bipartite planar class

If G=(A,B;E) is bipartite, the coloring requirements at vertices of B constrain only the colors of A, and vice versa. Hence the two sides can be solved independently by planar Boolean CSP instances whose constraints are R_j, where j is the degree of the corresponding vertex (isolated vertices impose nothing).

For maximum degree ≤4, all R_1,…,R_4 are self-complementary and their cyclic difference relations are even delta-matroids, in fact ordinary matroid basis families. Specifically:
- dR_1 has only the empty support;
- dR_2 has only {1,2};
- dR_3 has all two-element supports;
- dR_4 has the four adjacent pairs of a 4-cycle, equivalently one element from {1,3} and one from {2,4}.

The planar CSP dichotomy, Theorem 5(2), therefore solves both side instances in polynomial time. Planarity of their incidence graph is inherited from G, and the input's actual cyclic embedding order can be used at each vertex since the relations are symmetric. Combining the two assignments finishes the full coloring. Thus degree five is the sharp NP-hardness threshold for the stated bipartite planar class (unless P=NP).

## 4. Source and priority audit

The original source v3 dated 10 Dec 2026 distinguishes partial from full coloring, gives its own full three-color proof, and explicitly leaves the two-color case in the discussion of complexity. The private leaf device is also used in the source's Proposition 26; we credit that idea and the earlier Dvořák–Kupec/Kazda–Kolmogorov–Rolínek planar Boolean CSP theorem. The reduction above specifies the missing two-color constraint and gives the bounded-degree strengthening. A bounded search of the original author publication record, WRS papers and answers, TruReTuring, Transoperability, IIS, Diderot, math.distributed, AFTD and ordinary literature using the exact paper ID/title and full CFON 2-coloring terminology found prior hardness for partial coloring, but no directly matching full planar case. The proof is a candidate answer pending external review.
