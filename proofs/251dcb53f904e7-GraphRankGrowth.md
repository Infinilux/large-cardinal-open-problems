# The asymptotic size of universal finite-rank graph witnesses

**Candidate complete answer to Question 7.4** of López-Callejas–Navarro-Castillo, [*A rank function for Fraïssé classes and the rank property*, arXiv:2604.14461v3, §7](https://arxiv.org/html/2604.14461v3#S7). In the notation of the question, for n≥2,
```
2^n−2 ≤ N(n) ≤ 2^n−1 .
```
Thus N(n)∼2^n, with uncertainty of at most one at each n. This fully determines the requested growth rate without asserting which of the two integers is exact in general. N(1)=1 as in the source.

## 1. The upper bound

Use the paper's compact layered tournament construction in §5 as inspiration, now for simple undirected graphs. Form a graph G_n with the levels L_i={0,1}^i for i=0,...,n−1 (distinct tagged levels). Make each level independent. For i<j, join vertex (i,s) to (j,t) precisely when the i-th coordinate of t is 1. Hence |G_n|=Σ_{i<n}2^i=2^n−1.

If the current position F contains one chosen vertex from each of the first j levels, every requested one-vertex adjacency type over F is realized by the corresponding bit vector in L_j. Backward finite induction using Definition 2.3 therefore gives rk_{G_n}(F)≥n−j, including rk(G_n)≥n. If X contains G_n induced, the same responses are available in X, so rk(X)≥n by the rank recursion. In particular any X containing all graphs of this many vertices contains G_n, giving the upper bound.

## 2. Lower bounds on local type cells

For a finite set F in a graph X and an adjacency type U⊆F, let C_X(F,U) be the set of vertices x∈X−F whose neighbors in F are exactly U. We first prove: if rk_X(F)≥r for a natural number r, then
|C_X(F,U)|≥2^r−1
for every U⊆F.

For r=0 the assertion is trivial. If rk_X(F)≥r+1, choose w in the indicated type with rk_X(F∪{w})≥r. Its two refinements (adjacent to w or not) are disjoint cells in C_X(F,U)−{w}, each with at least 2^r−1 vertices by induction. Together with w this yields 2^{r+1}−1.

## 3. Nearly sharp lower bound via separate components

For N≥1 let X_N be the disjoint union of copies of all N-vertex simple graphs. It is a graph in the class σF, and contains each graph of cardinality N induced. If desired, repeat every copy countably often to make X_N countably infinite. Refer to the chosen copies as components, whether or not a particular copy is connected.

A position F spanning two or more copies has rank 0: the type demanding adjacency to vertices of two distinct copies cannot be realized. If nonempty F is contained in one copy C, every nonzero type U≠∅ over F has all its realizations inside C. The preceding bound gives at least 2^r−1 such internal vertices whenever rk_{X_N}(F)≥r.

The zero type, restricted to that copy, has at least 2^r−2 vertices when r≥1. This is automatic for r=1. For r≥2, choose a realizing w of the zero type with rank of F∪{w} at least r−1≥1. It must lie in C, because spanning copies forces rank 0. Refine the zero type over F by adjacency to w. The zero refinement has at least 2^{r−1}−2 internal realizations by induction, and the nonzero refinement {w} has at least 2^{r−1}−1 internal realizations by the previous lemma. Adding w gives 2^r−2 distinct internal zero-type realizers.

If rk(X_N)≥n≥2, the definition at the empty position provides a vertex v with rk_{X_N}({v})≥n−1. In its own copy there are at least 2^{n−1}−1 neighbors, at least 2^{n−1}−2 other nonneighbors, and v itself. Its copy must have order at least
1+(2^{n−1}−1)+(2^{n−1}−2)=2^n−2.
Thus for all N<2^n−2, X_N is a counterexample to the property defining N(n); this proves the lower bound. Combining both inequalities yields the claimed asymptotic equivalence.

## Source and priority

Definition 2.3, the analogous tournament construction and compactness remarks in §5, and the explicit growth-rate Question 7.4 are taken from the current v3 (2026-06-02). The source gives only the early exact values N(1),N(2) and the weaker bounds for N(3). The two type-cell lemmas and disjoint-copy construction give the asymptotically sharp result. A bounded prior search of the actual WRS corpus and TruReTuring list, targeted source ID/title/author/Fraïssé rank property queries and other public proof indexes found no matching answer; external review pending.
