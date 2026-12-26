# The three local conditions do not suffice for vertex-set path representations

**Status:** complete negative answer to the proposed sufficiency question following Theorem 3.2 in Chudnovsky–Nguyen–Scott–Seymour, *The vertex sets of subtrees of a tree*, arXiv:2506.03603, PDF p. 7, https://arxiv.org/pdf/2506.03603#page=7. It is not a classification of all representable hypergraphs. Independent mathematical verification passed; outside review and Lean formalization pending. The question remains in the published article, Electronic Journal of Combinatorics 33(2), P2.7, 2026, https://doi.org/10.37236/14646, PDF p. 7. No subsequent solution was found in our search.

The authors ask whether a finite family of nonempty subsets of W admits a tree on W in which each subset is the vertex set of a path, given the finite Helly property, chordality of the intersection graph, and the property that for each S_0, the intersections of other members with S_0 admit a common interval ordering (equivalently, satisfy Theorem 3.1 in the source).

## A smaller counterexample: five points, three members

Let Q={1,2}, W=Q∪{a,b,c}, and take just the three sets Q∪{a,b}, Q∪{b,c}, Q∪{c,a}. They all contain Q, so Helly holds and the intersection graph K_3 is chordal. Within Q∪{a,b} the two proper intersections are Q∪{a} and Q∪{b}, simultaneously intervals under a,1,2,b. The other two local tests follow by cyclic permutation.

If they were paths in a common tree, the intersection of the three paths would induce the edge on Q. The pairwise intersections induce the three paths Q∪{a}, Q∪{b}, Q∪{c}; hence each of a,b,c is adjacent to exactly one endpoint of Q. Because the paths Q∪{a,b}, Q∪{b,c}, Q∪{c,a} cannot have a degree-three vertex, each of the pairs (a,b),(b,c),(c,a) must attach to opposite endpoints of Q. Two endpoints cannot accommodate three pairwise-opposite attachments. Contradiction.

This gives the direct negative answer with only five points and three hyperedges, and both counts are minimal. If |W|≤4 and W belongs to the family, the local condition on W gives a global path directly. Otherwise every member has at most three vertices; the source's finite Helly–chordal subtree theorem gives a tree support, and any connected subtree with at most three vertices is a path. Finally any family of at most two nonempty sets has a path support: order the first set minus the second, then their intersection, then the second minus the first, appending any unused points at the end. Disjoint sets are handled by the same ordering with an empty intersection.

## An infinite family: arbitrary bipartiteness obstructions

The example extends uniformly to any finite simple graph H on X. Choose a disjoint two-point set Q={1,2}, and a ground set Q∪X. Include the hyperedges Q, Q∪{x} for all x∈X, and Q∪{x,y} for every xy∈E(H). All hyperedges contain Q, so the intersection graph is complete and Helly holds. The local interval test is automatic: any hyperedge has at most two elements outside Q. On a largest hyperedge Q∪{x,y}, order x,1,2,y; intersections with other hyperedges are Q, Q∪{x}, Q∪{y}, or the whole hyperedge, all intervals. The smaller hyperedges likewise admit such an order.

The family is representable as paths of a tree on Q∪X exactly when H is bipartite. Indeed, Q forces an edge and Q∪{x} forces x to attach to exactly one endpoint. Each edge xy of H then requires those two attachments to be opposite, otherwise Q∪{x,y} branches. This gives a two-coloring of H. Conversely a two-coloring defines a tree by attaching each x as a leaf to its assigned endpoint of Q, and each required hyperedge is a path. Thus nonbipartite graphs give an infinite class of counterexamples to the three proposed conditions; the five-point example above already suffices without the redundant smaller hyperedges.

## Literature boundary: finite recognition was previously characterized

The more general finite recognition question should not be described as open: Brandes, Cornelsen, Pampel and Sallaberry, *Path-based supports for hypergraphs*, Journal of Discrete Algorithms 14 (2012), 248–261, https://doi.org/10.1016/j.jda.2011.12.009, already provide a necessary-and-sufficient condition and polynomial-time recognition algorithm. Their criterion uses conflict graphs, and in the small example above the attachment conflict is exactly a triangle. The contribution here is specifically an explicit counterexample to the three conditions proposed in the 2026 paper, not a first finite recognition theorem. Their illustrative Figure 1 is not a counterexample satisfying those three conditions (it includes the whole ground set as a hyperedge, so the local condition there would demand an overall interval representation).

## A second counterexample: seven points

Let W={1,2,3,a,b,c,d}. Take the six subsets

S={a,1,2,3,b},   T={c,1,2,3,d},
A={a,1},   B={b,2},   C={c,1},   D={d,3}.

Every set is nonempty.

### Finite Helly

In the intersection graph, S and T are adjacent to each other and to all four two-element sets. Among those latter sets the only edge is A–C, since A∩C={1}. Every clique is contained in one of the three maximal cliques {S,T,A,C}, {S,T,B}, {S,T,D}; their intersections contain 1, 2, and 3 respectively. Hence any pairwise-intersecting subfamily has nonempty common intersection.

### Chordality

The same graph is chordal. Indeed S and T are universal vertices. Deleting them leaves one edge and two isolated vertices. No induced cycle of length at least four can contain a universal vertex, and the remaining graph has no cycle at all.

### Every local family has an interval ordering

On S use the order a,1,3,2,b. Its nontrivial proper intersections with the family are S∩T={1,2,3}, S∩A={a,1}, S∩B={b,2}, S∩C={1}, and S∩D={3}. These are consecutive in that order.

On T use the order c,1,2,3,d. Its intersections with S, C, D are the consecutive sets {1,2,3}, {c,1}, {d,3}; its intersections with A and B are the singletons {1},{2}. Every subset of any of the two-element sets has an interval representation in either ordering of that set (the empty intersection imposes no constraint). Thus all six local tests hold, including Tucker's condition by the equivalence in Theorem 3.1.

### No global tree of paths

Suppose a tree U on W represented every member as the vertex set of a path. The two-element sets force the four edges a1,b2,c1,d3 in U. The intersection Q=S∩T={1,2,3} must be the vertex set of a path: connected subgraphs of a tree meeting nontrivially have connected vertex intersection, and a connected segment of a path is a path. In particular U[Q] is a single three-vertex path.

Because U[S] must itself be a path, the edges a1 and b2 imply that neither 1 nor 2 can be the middle vertex of U[Q]; otherwise that vertex would have three incident edges within U[S]. Therefore the two endpoints of U[Q] must be 1,2 and its middle vertex must be 3.

But applying the same reasoning to U[T] using c1 and d3 forces the endpoints of U[Q] to be 1,3 and its middle vertex to be 2. This is impossible. The contradiction proves that no such U exists.

All hypotheses of the proposed sufficient condition hold, with only seven vertices and six members. Hence the answer to the sufficiency question is negative, already in the finite case.
