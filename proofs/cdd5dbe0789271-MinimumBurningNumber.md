# Exact minimum burning numbers of k-branching trees

**Candidate complete answer to the minimum-burning-number subquestion** in Jansson–Kulamarva–Murakami–Verhulst, [*Burning Graph Powers and Branching Trees*, arXiv:2604.23004v1, §5](https://arxiv.org/html/2604.23004v1#S5), MFCS 2026. The source explicitly asks for the minimum and maximum burning numbers among trees with degrees 1 or k on n vertices, and the inverse order question. We solve the minimum and equivalently the maximal achievable order at a specified burning number; the general maximum-burning-number counterpart remains open.

Let k≥3 and n=(k−1)m+2, m≥1. Let
```
B_j = 1+k((k−1)^j−1)/(k−2),
M_k(t)=Σ_{j=0}^{t−2} B_j + floor((t−2)/(k−2)),  t≥2.
```
Then the smallest burning number of a k-branching tree of order n is
```
min {t≥2 : m≤M_k(t)}.
```
For n=2 the tree is an edge with burning number 2; for k=2 the trees are paths and the known formula is ceil(sqrt(n)). A singleton is handled separately if permitted by a convention about degree zero.

## 1. Upper bound on order achievable in t rounds

The internal vertices of a k-branching tree T induce a tree H of maximum degree at most k, with m vertices (the handshaking identity gives the stated n formula). T is recovered by attaching k−deg_H(v) leaves at each vertex v of H.

We use the standard ball-cover characterization of burning in at most t rounds: a cover by balls of radii t−1,t−2,...,0 suffices. Indeed if a planned ignition is already burned by an earlier ignition, its entire eventual ball is covered by that earlier fire; one may ignite any still-unburned vertex instead, or terminate early if all are burned. For a tree of m≥1 internal vertices we may move every positive-radius center that is a leaf to its adjacent internal vertex without losing coverage, since distances to all other vertices decrease and the original center is within radius one.

Suppose T can burn in t rounds. For each positive-radius center with radius r, take the ball of radius r−1 in H about the same center. Their union I contains at most Σ_{j=0}^{t−2}B_j vertices: a ball of radius j in any tree of max degree k has at most B_j vertices by the layer count. The induced forest H[I] has c≤t−1 connected components, since these balls are connected and there are t−1 positive-radius balls. Write W=H−I.

Every leaf of T attached to W is outside all positive-radius balls, because a distance r−1 or less from the center to its parent would be required. At most one such leaf can be covered by the radius-zero center. Thus
Σ_{v∈W}(k−deg_H(v))≤1,
or Σ_{v∈W}deg_H(v)≥k|W|−1.

If W is nonempty, contract each I-component to a vertex. The resulting graph is a tree on |W|+c vertices; the degrees of W are unchanged since H is a tree, and each contracted vertex has degree at least one. The handshaking identity gives
```
k|W|−1+c ≤ 2(|W|+c−1).
```
Consequently |W|≤floor((c−1)/(k−2))≤floor((t−2)/(k−2)). This bound also holds when W is empty. It follows that m≤M_k(t).

## 2. Sharp extremal construction

Fix t≥2. Start with c=t−1 disjoint full k-regular tree balls of radii 0,1,...,t−2, each having B_j vertices (organize as finite balls in the infinite k-regular tree). Let w=floor((t−2)/(k−2)).

If w>0, add w new vertices as a path W, choose an endpoint u, and target degree k−1 for u and k for every other path vertex. Every path vertex needs at least one additional incident edge, and the total number of incident edges needed from the balls is
kw−1−2(w−1)=(k−2)w+1≤c.
For every missing degree choose a distinct full ball and connect its boundary vertex to that path vertex. Any remaining balls are connected as a chain extending from one attached ball, using boundary vertices. When w=0 just connect all c balls in a chain by their boundary vertices. Attaching these edges does not exceed degree k at a boundary (a radius-positive boundary initially has degree one, while the radius-zero vertex has degree zero; at most two new edges are incident at any one such vertex). The resulting core H has exactly M_k(t) vertices and maximum degree at most k.

Create T by attaching k−deg_H(v) fresh leaves to every core vertex v. For the ball of core radius j, burn from its center with radius j+1. This covers the whole core ball, every leaf attached to it, and every adjacent path vertex attached at a boundary. If w>0 all path vertices are hit, and the only possible remaining attached leaf is the single leaf at u; reserve the radius-zero ignition for it. If w=0 no leaf remains uncovered, so the radius-zero choice is immaterial. Thus b(T)≤t. Because M_k(t−1)<M_k(t) for t>2, the upper bound of Section 1 actually forces b(T)=t at the extremal order (also b(T)=2 for t=2).

## 3. All intermediate core sizes and inverse problem

If the desired core order m is smaller than M_k(t), reduce the constructed H by repeatedly removing a leaf of H, until exactly m vertices remain. In T this corresponds to deleting the k−1 attached leaves at that core endpoint, thereby turning it into an ordinary leaf, while retaining its edge to the remaining core. Each new k-branching T' is a connected subtree of T, and hence isometric. Burning does not increase: project the old ball centers onto the subtree, which cannot increase distances to its vertices. The minimum formula follows from this construction and the necessary bound.

For a given burning number t≥2, the largest realizable order is exactly (k−1)M_k(t)+2. This is the sharp top-end inverse conclusion; it does not enumerate every possible order for a given t when other trees of smaller size can have higher burning number.

The general maximum problem is substantially harder. For m≥2 and k≥m+1, every core vertex of any m-vertex tree H has at least two attached leaves in the corresponding k-branching tree. The preceding W argument then forces W empty whenever T burns in t rounds. Thus b(H)≤t−1, and conversely burning H and allowing one extra round covers every attached leaf. Therefore b(T)=b(H)+1 in this range, and taking the maximum over all such H recovers the classical maximum burning-number problem for m-vertex trees. We make no claim to solve that conjecture.

## Source and priority

The precise last paragraph of §5 asks for the minimum and maximum in the k-branching (not k⁺-branching) class. The minimum and its extremal inverse are solved together, conservatively counted as one independently requested part. Source current version, actual WRS paper/answers, TR/Trans/Omega, IIS/Luminary (paper ID, MFCS ID, title, authors, exact minimum question), and targeted academic searches yielded no matching general exact formula. Auxiliary independent small-parameter construction tests passed, but no finite enumeration is used to prove the theorem. External peer review and global priority remain unconfirmed.
