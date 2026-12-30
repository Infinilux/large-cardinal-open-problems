# Screewidth of outerplanar graphs: a star separator proof

**Earlier solution:** Zixuan He, [WRS-P009005-v1, 13 December 2026](https://worldresearchstate.com/research/papers/WRS-P009005/v/1/#answer-ae60924065aaaafe), already proved the stronger outerplanar bound 3√(3n). Our argument is an independent alternative (also gives the stated general planar/treewidth bound); not counted as a new answer to the original outerplanar question.

**Status:** complete elementary paper proof of the affirmative answer to Question 5.1; checked directly against the definitions and independently audited within this project. External review and Lean verification pending. The key star-separator observation has also appeared in related recent work (see below); we do not claim priority for that observation.

Source problem: Doel Rivera Laboy, *The scramble number of outerplanar graphs*, arXiv:2609.03755v2, §5, Question 5.1, https://arxiv.org/pdf/2609.03755v2#page=13. The paper asks whether every simple outerplanar graph on n vertices has screewidth O(√n). We use the definition of screewidth from Cenek et al., *Scramble number and tree-cut decompositions*, https://arxiv.org/pdf/2209.01459, §2.

## Theorem

If G is a finite simple planar graph of treewidth at most k, with n≥1 vertices, then for every integer t≥1,

    scw(G) ≤ 2 (t + (k+1)n/(t+1)).

In particular, taking t=ceil(√((k+1)n)) gives

    scw(G) ≤ 4 ceil(√((k+1)n)).

Since a simple outerplanar graph has treewidth at most 2, this gives scw(G) ≤ 4 ceil(√(3n)), an affirmative answer to Question 5.1.

## 1. A small separator with bounded components

Take a finite tree decomposition (T,(B_v)_{v∈T}) with |B_v|≤k+1. Assign each vertex x of G to one node of T whose bag contains x. Give each node weight equal to the number of assigned vertices. Total weight is n. Root T, and process its nodes bottom-up. At a node, add its own weight to the residual weights reported by its children. If the total exceeds t, mark this node and reset its residual weight to zero; otherwise report the total to the parent.

Each marked node charges a disjoint set of at least t+1 assigned graph vertices, because marked descendants reported zero and no charged vertex is subsequently counted again. Hence at most n/(t+1) nodes are marked. Every component of T after deleting the marked nodes has weight at most t: its highest node is unmarked, and its residual weight is precisely the total weight of the nodes in that component.

Let S be the union of the bags at the marked nodes. Then

    |S| ≤ (k+1)n/(t+1).

For a graph vertex outside S, its entire connected subtree of containing bags avoids the marked nodes; it thus lies in a single component of the remaining decomposition tree, as does its assigned node. If two vertices outside S are adjacent, some decomposition bag contains both, so their assigned nodes lie in the same component. Consequently every component C of G−S has |C|≤t.

## 2. A star-shaped tree-cut decomposition

Put all vertices of S in the center bag of a star. Put each nonempty connected component C of G−S in its own leaf bag. This is a tree-cut decomposition (allowing the center bag to be empty). A link from the center to the leaf C has adhesion exactly E(C,S).

Every node adhesion is empty: at the center there are no edges between distinct components of G−S, and at a leaf deleting that leaf does not separate any two other bags. Thus the width is exactly

    max(|S|, max_C |C|, max_C |E(C,S)|),

with the obvious empty-component convention.

This general star-tree-cut observation has appeared independently in recent work on graph powers, e.g. *Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers*, theorem 2.3, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/. We have given the short proof here to make the application self-contained.

## 3. Planar sparsity controls every link

The graph consisting of vertex set C∪S and just the edges E(C,S) is a simple bipartite planar graph. If it has at least three vertices, its edge count is at most 2(|C|+|S|)−4 by the standard bipartite planar edge bound (or by applying that bound componentwise); for fewer vertices the weaker inequality |E(C,S)|≤2(|C|+|S|) still holds. Therefore for every C,

    |E(C,S)| ≤ 2 (t+|S|).

Substituting §1 into the star width formula proves the stated inequality. With t=ceil(√((k+1)n)), one has (k+1)n/(t+1)≤t, hence scw(G)≤4t. Outerplanar graphs have treewidth at most two, so the conclusion follows.

This also yields the O(n^(3/4)) screewidth bound for arbitrary simple planar graphs by the classical O(√n) treewidth bound. It does **not** establish the conjectured O(√n) bound for all planar graphs, nor the O(√n) gonality question in Q5.2. The original outerplanar scramble bound has a smaller leading constant; our result concerns the stronger upper-bound invariant screewidth, and is only intended to settle its order of magnitude.

中文：先利用宽度为 2 的树分解，在不到 3n/(t+1) 个顶点组成的分隔集中移除所有大连通块，使剩余每块至多 t 个顶点。分隔集作星形树分割的中心，每个连通块作一个叶子。叶子到中心的边构成简单二部平面图，至多 2(t+|S|) 条。取 t≈√(3n)，直接得到全体外平面图的 screewidth 为 O(√n)。
