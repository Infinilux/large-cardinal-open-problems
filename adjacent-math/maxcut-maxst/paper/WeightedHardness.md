# Weighted MaxCut above the maximum spanning tree is W[1]-hard

**Source:** Khargeliia–Sagunov, *Exploiting Spanning Trees for Directed Acyclicity*, ESA 2026, [§6 Open Question 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.118/LIPIcs.ESA.2026.118.html#sec-6), DOI 10.4230/LIPIcs.ESA.2026.118; [arXiv:2607.07705](https://arxiv.org/abs/2607.07705). This question asks whether one can find a cut of weight at least w(MaxST(G,w))+k in fixed-parameter time for positive integer weights. We prove W[1]-hardness for the excess parameter k, so the answer is negative unless FPT=W[1].

Reduce from parameterized Independent Set, restricted to k≥2. We can assume the input simple graph H has minimum degree at least two: append two adjacent vertices both adjacent to every old vertex. Any independent set of size at least two uses only old vertices, and the resulting graph (for nonempty input) has minimum degree ≥2. Trivial empty-input cases can be handled directly.

Introduce a new center c adjacent to all vertices v of H; assign those star edges weight deg_H(v)−1, and each original H-edge weight 1. Let T be the spanning star. T is a maximum-weight spanning tree: every alternative spanning tree has exactly |V(H)| edges, and replacing star edges of weight at least 1 with original edges of weight 1 cannot increase its weight. The construction uses positive integers throughout.

Put c on one side of a cut and initially all old vertices on the other, cutting precisely the star (weight w(T)). Every cut, after possibly reversing the names of its two sides, is obtained by moving a subset S⊂V(H) to c's side. Its gain relative to w(T) is
```
e_H(S,V(H)\S) − Σ_{v∈S}(deg_H(v)−1)
= |S| − 2e_H(S).
```
If H[S] contains an edge, choose an endpoint of positive induced degree d_S(v) and remove it from S; the expression increases by 2d_S(v)−1≥1. Repeatedly removing such a vertex reaches an independent set, where the expression is its size. Conversely any independent set S realizes gain |S|. Hence the maximum excess weight is **exactly α(H)**. In particular a cut reaching weight w(MaxST)+k exists if and only if H has an independent set of size k. The reduction is polynomial and leaves k unchanged, proving W[1]-hardness. The construction also belongs to the source's allowed rational-weight range w≥1.

This does not contradict fixed-parameter tractability of the unweighted above-spanning-tree case, or weighted MaxCut above the different Poljak–Turzík guarantee. We do not claim an unconditional separation of FPT and W[1] or settle the other five questions.

**Source audit:** original numbered question and author/version checked, along with actual WRS index, IIS claims, aiXiv and Transoperability full index searches, Hexagon and ordinary author/title/weighted-MaxCut/maximum-spanning-tree queries (2026-12-27). No directly matching reduction was found; existing unweighted results and algorithms for the Poljak–Turzík parameter are credited to their authors. This is a candidate proof pending external review, not an absolute priority claim.