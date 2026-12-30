# Sharp scramble-number bounds for simple planar graphs

**Result.** The maximum scramble number of an (n)-vertex simple planar graph is Θ(n^(2/3)). In particular the proposed O(√n) upper bound fails. This note gives the planar lower-bound construction and an elementary proof of the matching upper bound. It contains no Lean formalization.

A scramble is a family of nonempty connected vertex sets, called eggs. Its order is min(h,e), where h is the smallest size of a vertex set meeting every egg, and e is the smallest number of edges whose deletion leaves two components each containing an egg (infinity if no such cut exists). The scramble number is the maximum order.

## Planar lower bound

For any integer k≥2 take k disjoint k-by-k square grids and a vertex x. From x to each of the k top-row vertices in each grid add k paths of length two. Their middle vertices are all distinct and are outside the grids. The graph is simple and has N=2k^3+1 vertices. For planarity, embed one grid with its top row on the boundary of the unbounded face. Draw the fan from x to that row above the grid, replace each spoke by parallel arcs in its own narrow strip, and subdivide each arc once. The result is simple; the graph is the planar one-vertex sum of k such blocks at x.

Put q=⌈k/2⌉. Take as eggs the connected subsets of individual grids containing at least q top-row vertices.

* A set meeting every egg must contain at least q vertices of each grid. Otherwise there remain an untouched row and at least k-q+1≥q untouched columns. Their union is connected, includes their top-row vertices and avoids the proposed hitting set. Thus h≥kq.
* Any separating edge set leaves an egg in a component not containing x. The egg has at least q top-row vertices. Their kq two-edge paths to x are mutually edge-disjoint, so the edge set must meet every one of these paths. Thus e≥kq.

Therefore sn(G)≥kq≥k^2/2=Ω(N^(2/3)). Padding with leaves preserves both lower bounds and permits every intermediate vertex count. Adding edges in a planar completion on the same vertex set also preserves the lower bound, since eggs remain connected and no cut becomes smaller. In particular the same order is attained by some maximal planar graphs.

## Elementary matching upper bound

By the [Lipton–Tarjan planar separator theorem](https://doi.org/10.1137/0136016), for any r≥1 there is a vertex set S of size O(n/√r) leaving every component of size at most r. Indeed recurse until size at most r. At an active node of size m, charge a separator of size at most c√m by c/√m per vertex. Sizes on each surviving chain fall by a factor at most 2/3; reading the chain backward gives geometric sum at most c/((1-√(2/3))√r) per vertex.

If h>|S|+r, there must be eggs disjoint from S in two different components of G-S. Otherwise S and the sole component containing an egg disjoint from S (if any) meet all eggs. Pick one such component P. The edges leaving it go to S and form a simple bipartite planar graph on at most r+|S| vertices, so there are at most 2(r+|S|) such edges. Deleting them separates the two eggs. Therefore every scramble has order at most 2(r+|S|). Take r=⌈n^(2/3)⌉.

## Literature and scope

[Rivera Laboy, *The scramble number of outerplanar graphs*, §1](https://arxiv.org/pdf/2609.03755v2) records the square-root question and proves it for outerplanar graphs. The upper exponent 2/3 was already proved by [Eriksson, AIRR v1](https://airr.science/papers/ARR-2026-7VSD5G2CSW93E8R4/). Its matching lower bound was for the larger class of 1-apex planar graphs, using an apex adjacent to all grid vertices; that source leaves genuine planarity open. The construction above uses only exterior-row connections and proves the lower bound within simple planar graphs. Paper proof, checked independently; not externally refereed.

