# Strong amalgamation and the full extension property do not imply the Rank Property

**Candidate complete negative answer to the explicit second subquestion of Question 7.2** of López-Callejas–Navarro-Castillo, [*A rank function for Fraïssé classes and the rank property*, arXiv:2604.14461v3, §7](https://arxiv.org/html/2604.14461v3#S7). In particular, free amalgamation cannot be replaced by strong amalgamation in Theorem 4.18 with the remaining hypotheses unchanged. The broader request to classify the weakest sufficient amalgamation condition is not answered.

## 1. A direct counterexample

Let F consist of all finite complete simple graphs, viewed in the finite relational language with one irreflexive symmetric binary symbol. This is a Fraïssé class. It has the strong amalgamation property: take the disjoint union over the common induced complete graph, keeping all new vertices distinct, and complete all edges. It has the full extension property of Definitions 4.2–4.3 because adding a new vertex adjacent to every old one stays in F.

Every at most countable member X of σF is complete. If X is finite, Definition 2.3 gives rk_X(A)=|X−A| for every finite A by elementary induction: there is exactly one prime extension type, realized by any unused vertex. If X is infinite, every finite A can continue forever by choosing another vertex, so the same recursion, or Proposition 2.6, gives infinite rank. Thus no countably infinite ordinal rank occurs and the Rank Property fails. The counterexample genuinely satisfies FEP in the irreflexive binary signature, unlike merely invoking the empty relational language.

## 2. A nondegenerate counterexample with both edges and nonedges

Let F instead consist of all finite complete multipartite graphs: the complement of an equivalence relation away from the diagonal. This is again a Fraïssé class with strong amalgamation. To amalgamate two finite graphs over A, use the corresponding equivalence relations, keeping all new vertices distinct and joining the classes from the two sides exactly when both meet the same equivalence class of A; keep all other classes separate. This induces the original relation on each side and is a strong amalgam. Adding a new singleton part makes a full prime extension, so FEP holds.

Every at most countable X in σF is complete multipartite. If X has infinitely many infinite parts, the second player in the rank game from the empty set can always select vertices in infinite parts: a requested extension either adds a point to an already used part or starts a new part. Both kinds of move are always possible within infinite parts, with no finite history exhausting the supply. Hence rk(X)=∞.

If X has only m infinite parts, then rk(X)≤ω+m. Indeed any finite position containing a point in a finite part has finite rank: repeatedly request another point in the same part, as allowed by F, until that finite part is exhausted. If rk(X)≥ω+m+1, the recursive definition would allow m+1 successive requests for a full extension (a new vertex adjacent to all previously used vertices), each producing an extension of the required descending rank, and leaving a position of rank at least ω. These m+1 pairwise adjacent vertices belong to different parts. Since at most m parts are infinite, at least one belongs to a finite part, contradiction. This proves the bound.

Thus every ordinal-valued rank of a countable complete multipartite graph is at most ω+m for some finite m. In particular ω·2 is not realized: this nontrivial relational class also lacks the Rank Property, despite SAP, FEP, mixed adjacency types, and the same finite irreflexive language as in the original theorem.

## Source and priority

The original v3 Question 7.2 expressly asks the independent yes/no strengthening of Theorem 4.18. Definition 4.3 and Section 4's irreflexivity hypothesis were checked; both examples satisfy them. The current v3, the actual WRS/TruReTuring indexes for this paper, and targeted terminology searches found no direct prior answer. The basic theory of strong amalgamation of equivalence relations and the paper's rank recursion are standard and credited. We count only the explicit second yes/no question. External review pending.
