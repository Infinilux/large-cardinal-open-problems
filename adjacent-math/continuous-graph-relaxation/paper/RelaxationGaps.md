# Two elementary relaxation-gap bounds for unit-length metric graphs

**Status:** complete paper arguments, independently checking source conventions and priority; no claim of publication priority. The 2025 survey v2 explicitly lists both questions as open. A later search found no primary-source solution for these precise bounds, but that does not establish novelty. This separate directory is a cross-area research result, not a large-cardinal theorem.

Source: Grigoriev and Faulkner, [*Combinatorial properties of continuous graphs: A survey of challenges, solutions and open problems*, arXiv:2501.14554v2](https://arxiv.org/pdf/2501.14554v2), Definitions 1–10, §3.1 relaxation gap, and §3.2 relaxation gap. Use their unit-length shortest-path realization Γ(G) of a finite simple graph G=(V,E), with isolated vertices treated as isolated points if present. Distances between different connected components are infinite.

Write α(G), β(G) for independence and vertex-cover numbers; write α₁(Γ) for the maximum size of a set with mutual distances at least 2, and β₁(Γ) for the minimum size of a cover of the metric graph by closed balls of radius 1. If isolated points are included in the material to be covered, this only increases β₁ and does not affect the upper bound below.

## 1. The vertex-cover bound

**Theorem.** For every finite graph G,

    β(G) ≤ 2 β₁(Γ(G)).

The supremum of the ratio for graphs with β₁>0 is 2, approached by complete graphs of even order.

**Proof.** Let B be any finite radius-1 cover, with center set P. Round a center p to its supporting vertices: if p is a vertex use {p}; if p lies in the interior of an edge xy use {x,y}. Let S be the union of these sets. Then |S| ≤ 2|P| ≤ 2|B|.

For every graph edge uv, let m be its midpoint in Γ. Some center p in P satisfies d(p,m) ≤ 1. We claim one of the rounded vertices of p is u or v. If p is already on uv this is immediate. Otherwise any path from p to m must arrive at u or v before traveling the final half of uv. If p is a vertex distinct from u and v, every path to u or v has length at least 1 because all graph edges have unit length. If p lies in the interior of xy with {x,y} disjoint from {u,v}, every path from p must first leave xy through x or y and must then traverse a path between distinct vertices before arriving at u or v. That middle portion has length at least 1. Either case would give d(p,m) ≥ 1+1/2 > 1. Disconnected cases cannot cover m at all. Contradiction. Thus S meets {u,v} for every edge, so S is a vertex cover. Minimizing over B proves the inequality.

For sharpness take K_(2m). Its vertex-cover number is 2m−1. Midpoints of a perfect matching form a radius-1 cover: each vertex is at distance 1/2 from its matched midpoint, and any point of any unit edge is at distance at most 1/2 from some endpoint. The cover has m centers. Together with the upper bound just proved and integrality we obtain β₁(Γ(K_(2m)))=m, hence the exact ratio 2−1/m tends to 2. (The survey's displayed inequality sign in its example is reversed for the stated upper estimate on the denominator; the exact count here resolves that.)

## 2. The independence bound (including odd order)

**Theorem.** For every finite simple graph G of order n≥2,

    α₁(Γ(G))/α(G) ≤ floor(n/2).

The bound is attained by K_n for every n≥2. In particular the survey's proposed bound n/2 is tight for even n and is not the exact maximum for odd n.

**Proof.** Let I be any set of points mutually at distance at least 2. For each p in I let R_p consist of the graph vertices at distance at most 1/2 from p. If p is itself a vertex this includes that vertex; if p is on a unit edge this contains at least the nearest endpoint. Each R_p is nonempty. The R_p are pairwise disjoint, since a shared vertex would give distance at most 1 between the two centers by the triangle inequality. In particular |I|≤n.

If G contains an edge, the inequality is strict. Indeed, if |I|=n, the disjoint nonempty R_p would each be singletons and partition V. No p could be an edge midpoint, because such a point has both endpoints in R_p. Thus every vertex u has an assigned center p_u with d(u,p_u)<1/2. For an edge uv, the assigned centers are distinct and

    d(p_u,p_v) ≤ d(p_u,u)+1+d(v,p_v) < 2,

a contradiction. Therefore α₁≤n−1 whenever G has an edge.

Now if α(G)≥2 and G has an edge, then α₁/α≤(n−1)/2, which is at most floor(n/2) for odd n and strictly smaller than n/2 for even n. If G is edgeless, its ratio is 1 (or no larger than 1 under the edge-only convention) and the assertion holds for n≥2.

It remains to consider α(G)=1, so G is complete. If two centers p,q have distance at least 2, neither can be a vertex: any vertex in K_n is at distance at most 1+1/2 from an arbitrary point. Hence they are interior points with edge supports. Choose nearest endpoints x of p and y of q. The shortest path distance obeys

    d(p,q) ≤ d(p,x)+d(x,y)+d(y,q) ≤ 1/2+1+1/2=2.

Equality must hold through the chain; in particular both p and q are midpoints. Their edges cannot meet since sharing an endpoint would give distance at most 1. Therefore a mutually 1-independent set of size at least 2 gives a matching, and has size at most floor(n/2); a singleton obeys the same bound for n≥2. Conversely midpoints of any maximum matching in K_n are pairwise distance exactly 2. Consequently α₁(Γ(K_n))=floor(n/2), attaining the desired bound.

The case n=1 has ratio 1 under the isolated-point convention, so the restriction n≥2 is essential for an n/2 statement.

## 3. Scope

Both proofs use the literal unit-edge shortest-path definitions. They do not use numerical enumeration or assumptions on graph connectivity, nor do they prove the other metric-graph questions in the source. The first is a rounding of any cover; the second is a packing argument. Proof assistants can check the discrete counting and metric implications separately. No claim of a completed full formalization is made at this point.

**中文：** ① 每个半径 1 球中心换成所在边的两个端点。任何边的中点受到覆盖，意味着所选端点至少有一个落在该边上，因此得到最多两倍大的顶点覆盖。偶数完全图趋近 2。② 对连续独立集，每个点半径 1/2 内的顶点集合非空且互不相交，有边时不能正好覆盖 n 个单独顶点。若普通独立数为 1，图就是完全图，而连续独立点只能是互不相交边的中点。由此得到精确最大比值 floor(n/2)，完全图达到。 


## 4. Same-paper triage

The July 2025 revision of the source explicitly records the radius-1 identity α₁(Γ)+β₁(Γ)=n as already established by Hartmann (thesis Theorem 3.4.2). It is not counted as a new result here. That revision also reports known discretization, polynomial certification, and hardness for non-unit-fraction radii; these are not repeated.

The remaining questions include general-radius bounds and approximation guarantees, metric coloring (including the planar three-color question), and recognition of bounded continuous bramble number. They are not consequences of the two relaxation-gap proofs above. The elementary bounds have been separated and recorded; the more general questions remain in the longer-term research pool rather than delaying the next ranked problem.

The previously compiled file [RelaxationCore.lean](../lean/RelaxationCore.lean) checks the exact rational midpoint inequality and abstract finite rounding/packing count using Lean 4.36.0, warnings as errors, with only standard Lean axioms and no sorry. The user subsequently requested paper-first work; complete metric-graph formalization is deferred, not claimed.
