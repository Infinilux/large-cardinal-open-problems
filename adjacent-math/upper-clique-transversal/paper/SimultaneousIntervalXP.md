# An XP algorithm for Upper Clique Transversal with a simultaneous interval representation

**Source.** Jaffke–de Lima–Nikabadi, *Upper Clique Transversal on Interval Graphs and Beyond*, MFCS 2026, [§5 Open Question 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.99/LIPIcs.MFCS.2026.99.html#sec-5), [DOI](https://doi.org/10.4230/LIPIcs.MFCS.2026.99). The source explicitly predicts an XP extension from intervals and separately asks about W[1]-hardness versus fixed-parameter tractability. We settle the **XP algorithmic direction**, given the representation as requested, not the full parameterized lower-bound question.

A simultaneous interval representation of number d assigns each vertex an interval I_v and a label set L_v⊆[d], with uv an edge iff the intervals intersect and the labels intersect. Given such a representation, we compute a maximum-cardinality inclusion-minimal set S meeting every maximal clique in time f(d)n^{O(2^d)}.

## 1. Bounding the active selected vertices

Vertices of empty label set are isolated, must belong to S, and can be deleted after adding their number to the output. For a minimal clique transversal S, each v∈S has a private maximal clique K_v, i.e. K_v∩S={v}. The intervals of K_v have a common point p_v by the interval Helly property. If another selected vertex w with the same (nonempty) label as v has I_w containing p_v, it is adjacent to every other member of K_v because v is. Maximality forces w∈K_v, a contradiction. Thus every selected interval has a point not covered by any other selected interval of its exact label type.

At any point p there are at most two selected intervals of one label type covering p. If three cover p, the intervals with the leftmost left endpoint and rightmost right endpoint jointly cover every one of the three intervals (they overlap at p). If these extremes are the same interval it alone covers the other two. In either case one interval has no private point. It follows that at every sweep position there are at most B=2(2^d−1) active selected vertices.

## 2. Enumerating maximal cliques

Each maximal clique's intervals share some endpoint p from the input (take the largest left endpoint). Its distinct label types form a pairwise intersecting family of nonempty subsets of [d]. Conversely, at any endpoint p and for any pairwise intersecting family T of nonempty label types, all vertices whose intervals contain p and whose labels lie in T form a clique. Enumerate these cliques, test maximality in the input graph, and deduplicate. Every maximal clique occurs, since for a common p and its label types every additional eligible vertex must already be in the clique by maximality. There are at most 2n·2^(2^d) candidates, with polynomial checking work each. Assign every maximal clique one common input endpoint p.

## 3. Sweep dynamic program

Sweep the sorted endpoint coordinates, introducing all left endpoints at a coordinate, then processing all maximal cliques assigned to that coordinate, then forgetting all right endpoints. This order handles closed intervals and endpoint ties.

The state stores the currently active selected vertices (at most B) and for each whether a private maximal clique has already been seen. Its value is the largest total number of selected vertices introduced so far among feasible histories leading to the state.

At an introduction, choose whether to include the vertex, initializing its flag to false if selected; reject if the active bound is exceeded. When processing a clique at its assigned point, every vertex of the clique is active, so the state determines its intersection with the selected set exactly. Reject if that intersection is empty; if it consists of one vertex mark that vertex's flag true. At a forgetting event, a selected vertex can be forgotten only when its private-clique flag is true, since every clique it belongs to has its assigned point at or before the vertex's right endpoint. Update values by maximizing over histories. Initialize and terminate with empty state.

Any minimal transversal defines a complete surviving DP history: the active bound follows from §1, every clique is hit, and every selected vertex's private witness occurs before it is forgotten. Conversely any complete surviving history hits every maximal clique and gives each selected vertex a private maximal clique, which is equivalent to inclusion-minimality. Hence the optimum DP value is precisely the upper clique transversal number. There are at most Σ_{i=0}^B binom(n,i)2^i states; representing a batch of introductions as individual steps avoids enumerating all its subsets at once, and the remaining processing is bounded by the clique count times polynomial work per state. This gives f(d)n^{O(2^d)} time, hence XP.

## Source and scope

The original question treats the representation as supplied, so no recognition step is assumed. This resolves the expressly stated XP upper-bound direction of Question 2. It leaves W[1]-hardness versus FPT open; neither is claimed from this algorithm. Prior-art checks of the official MFCS source, paper ID, authors and actual WRS/IIS/aiXiv/Hexagon/Transoperability indexes found no matching algorithm for this parameter. In particular related 2026 work on the solution-size parameter is different. External review remains pending.
