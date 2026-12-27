# Exact affine graph operations for mim-width and its variants

**Source.** Max Dupré la Tour, Manuel Lafond and Ndiamé Ndiaye, *On the Hardness of Recognizing Graphs of Small Mim-Width and Its Variants*, ICALP 2026, [§5 Open problems](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.83/LIPIcs.ICALP.2026.83.html#sec-5), [DOI](https://doi.org/10.4230/LIPIcs.ICALP.2026.83), [arXiv:2512.06186](https://arxiv.org/abs/2512.06186). The source explicitly asks for a graph operation increasing mim-width by one, alternatively one multiplying it by a constant, and analogues for other width parameters. We give one polynomial-size operation realizing every integer affine map w↦kw+l (k≥1,l≥0) simultaneously for the four ordinary source width parameters. This resolves the ordinary operation direction and yields all ordinary fixed-threshold hardness results above the known base thresholds; the linear case is not asserted.

## 1. Construction

Let n=|V(G)|, k≥1,l≥0, s=k+l. First assume G has an edge and s≥2. Set r=6sn+6s. Replace each vertex v with a cloud of r disjoint packets, each packet a clique of s vertices, labeled by layers 1,…,s. There are no edges between different packets of the same cloud. For distinct clouds v,u:

- in each of layers 1,…,k, connect every layer copy in v's cloud to every layer copy in u's cloud iff vu∈E(G);
- in each of the remaining l layers, connect every layer copy in v's cloud to every layer copy in u's cloud, independently of G;
- introduce no edges between different layers in distinct clouds.

Call the resulting graph H. The instance size is polynomial in n for fixed k,l (indeed nr s vertices). If s=1 the desired operation is the identity. If G is edgeless its width in every variant is zero: for l=0 return an edgeless graph; for l>0 use the construction with base K₂, k'=l,l'=0 (identity when l=1). The resulting width will be l by the nonempty-edge case of the proof.

For a cut, we consider the ordinary bipartite induced matching number (mim), the induced matching number with additional constraints on either one side (the source's two upper-induced matching numbers) or on both sides (sim). The source's omim and Omim cut measures are the minimum and maximum of the two one-sided values. The corresponding widths take the maximum over decomposition cuts and minimize over decompositions.

## 2. Upper bound

Take an optimal decomposition of G for the chosen parameter. Expand each vertex leaf to a rooted cloud subtree, grouping all leaves of each packet together, and the packets into a binary rooted tree. A cut of the new decomposition either separates entire clouds, isolates a subset of one packet, or isolates some whole packets of one cloud.

For cuts separating entire clouds, a matching decomposes into s independent layer matchings, since the only vertical edges are within a single cloud and cannot cross such a cut. Within each layer copies of the same original vertex on a given side have the same horizontal neighborhoods across the cut. A cross-cut induced matching can use at most one copy of the same original vertex: two such copies matched to different opposite endpoints would create an additional opposite-side edge. Hence each of the k G-layers contributes at most the corresponding original cut measure, also when the one-side or two-side restrictions are imposed. In a complete-graph layer the number is at most one. Conversely, choose a matching for each layer that attains its cut value and lift its endpoints to cloud copies, using **different packets within each cloud for different layers**. Such packets exist since r≥s. The lift preserves both cross-edge nonadjacency and required same-side nonadjacency: horizontal edges are only within a layer, and the chosen different packets have no vertical interference. Therefore each of the four elementary cut values is exactly k times the corresponding original value plus l (the cut is nontrivial). Taking min or max of the one-side values commutes with this formula.

If one side consists of part of a single packet, every cut matching has size at most s by the number of isolated-side vertices. If it consists of whole packets of one cloud, all crossing edges are horizontal into other clouds; the vertices of any one layer on the isolated side have identical neighbors on the other side, so at most one matched edge per layer occurs. Again the cut measure is at most s. Because G has an edge, every width considered is at least 1, so kw(G)+l≥s. This proves w(H)≤kw(G)+l.

The corresponding upper bound for a linear order is not immediate: a prefix within one cloud may also separate completed earlier and later clouds, allowing different horizontal matching edges to use copies of the split vertex on both sides. We do not use this unproved linear analogue.

## 3. Lower bound for ordinary branch decompositions

Let T be any ternary decomposition of H of width w for a chosen parameter. If w≥sn, the desired lower bound is immediate, since w(G)≤n and k n+l≤sn. Suppose w<sn.

For any edge cut of T, and any fixed cloud, the number of packets split by the cut is at most w: one edge crossing within each split packet gives a full induced matching, since distinct packets of a cloud have no edges between them. This lower bound applies to all four cut measures, including sim.

For each original vertex v, assign weight one to the sr leaves of its cloud in T and zero to the other leaves. Choose a weighted centroid c_v, so each branch emanating from it bears at most sr/2 of this weight. The centroid is an internal vertex (each individual leaf has weight at most one, sr>2). Its largest-weight branch has weight at least sr/3. Place a representative attachment point p_v inside the edge of that branch, choosing distinct points if several representatives share the same edge. Attach a new leaf for v there. The minimal subtree spanning all new leaves, with degree-two vertices suppressed, is a branch decomposition of G.

Consider a non-new-leaf edge cut of this representative tree. It comes from a cut across an original edge e of T (or a subdivided segment of such an edge), and every representative v's assigned side contains at least sr/3 leaves of its cloud: if the cut is off its incident edge, the side contains the centroid and hence at least sr/2; if on its incident edge both sides contain at least sr/3. At most (s−1)w of these leaves can come from split packets on that side, since there are at most w split packets. Consequently each assigned side contains at least s entire packets, by r=6sn+6s and w<sn. 

Any induced matching of the original cut lifts into each of the k G-layers on the corresponding sides of the H cut, and one edge can be taken across the cut in each complete-graph layer. Choose separate entire packets for different layers at each cloud. The resulting edges form an induced matching under each of the relevant restriction types: cross edges between different layers are absent; within-side vertical edges are avoided by disjoint packets; and horizontal within-layer edges reflect precisely the original same-side adjacency. Therefore for each elementary measure, H's corresponding cut value is at least k times G's cut value plus l. The min/max operations preserve these lower inequalities.

It remains to handle the new-leaf cuts, which may have measure one in G. Since G has an edge uv, the distinct attachment points of u,v are separated by some non-new-leaf edge segment of T. The corresponding H cut admits at least s matched edges by the same lifting. Therefore w≥s, and the new-leaf cuts of G also satisfy k·cut_value+l≤w. Thus G has a decomposition of width at most (w−l)/k. Minimize over T. Together with §2's ordinary branch decomposition construction this proves the exact equality for all four ordinary parameters:

    w(H)=kw(G)+l.

## 4. Consequences and precise scope

For ordinary mim-width, sim-width, omim-width and Omim-width the graph operation gives both requested additive and multiplicative transformations and all their nonnegative affine combinations. By the source's base NP-hardness the decision problem “width ≤c” is NP-hard for every fixed c≥2 for ordinary mim-width, and every fixed c≥1 for the other ordinary measures. Indeed apply the k=1,l=c−base transformation. Membership in NP for fixed c follows by guessing a decomposition and checking each cut for a matching of size c+1 by polynomial enumeration. The result does not establish hardness of ordinary mim-width one, or multiplicative approximation gaps. For linear mim-width and the other linear variants, the within-cloud cut obstruction stated above remains to be addressed.

## Source and priority audit

The official ICALP paper and original arXiv v1 list addition/multiplication operations and analogous width questions in §5. The original authors' NP-hardness at the base thresholds is explicitly credited. Actual WRS index (12,572 entries) queries for the arXiv ID, authors, mim-width and the ICALP DOI returned no matching answer; IIS, AIxIV, Hexagon, Transoperability, TruReTuring and ordinary/author follow-up search likewise found no matching affine operation. External review pending.
