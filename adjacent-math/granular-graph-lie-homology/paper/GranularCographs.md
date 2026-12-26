# Classification of granular cographs

**Candidate paper classification of a whole subclass of Problem 6.2, not yet refereed.** Use the complex and multigrading of Hanlon–Moon–Park, [arXiv:2612.37901](https://arxiv.org/abs/2612.37901), over C. A cograph is a graph without an induced P4 (equivalently built from singletons by disjoint unions and joins).

A cograph is granular if and only if each connected component is one of:

* a star (including one vertex);
* C4, K4, or the diamond (K4 with one edge missing);
* a triangle with 0, 1, 2, or 3 leaves attached directly to a single vertex;
* K4 with one leaf attached, or a diamond with one leaf attached to a degree-three vertex.

We use the [common-neighbor obstruction and complete multipartite classification](CommonNeighborObstructionAndMultipartite.md), the earlier classification of granular trees, and cycles. Granularity passes to induced subgraphs by putting zero weights outside them; disjoint union is handled by the multigraded Künneth theorem.

## 1. Structural reduction

A connected cograph on n≥5 vertices has disconnected complement, so is a join of the induced subgraphs on two groups of complement components. If both groups have at least two vertices, one has at least three, and the original graph contains K_{2,3} as a not-necessarily-induced subgraph. It is nongranular by the common-neighbor obstruction.

If there is no such grouping, the complement has exactly two components, one a singleton r. Indeed with three or more components one can group two or more vertices on each side when n≥5 (either a nontrivial component and the others, or two singleton components against the rest). Thus r is universal and deleting r leaves a disconnected cograph H. Any vertex of degree ≥3 in H shares at least three neighbors with r, impossible for a granular graph. H is P4-free with maximum degree at most two, so every connected component is K1, K2, P3, K3 or C4. A C4 component is excluded because two opposite vertices there have three common neighbors in the full graph (their two cycle neighbors and r).

If H has two nontrivial components, picking an edge in each gives the induced bowtie of two triangles sharing r, excluded below. If H is edgeless we get a star. If it has exactly one K2 component and l isolated vertices we get the triangle-with-leaves family classified in Section 2. If its only nontrivial component is K3 or P3, it gives K4 or a diamond, with l leaves on the universal vertex. For l≥2 these contain the obstructions in Section 3. For l≤1 these are granular by the small-graph results and Section 4. For n≤4 the connected cographs can be listed directly (the only excluded connected simple four-vertex graph with an induced P4 is P4 itself); these are the small cases in the statement. This reduces everything to the following proofs.

## 2. Triangle with leaves at one vertex

Let r be the common root, let a,b be the other triangle vertices, and let l extra vertices be leaves. A multidegree with some vertex of weight zero or degree+1 reduces to an induced smaller graph with a homological shift, as in the fixed-wedge argument in CommonNeighborObstructionAndMultipartite.md. Use induction on l: removing a or b gives a star, removing r leaves just an edge and isolated vertices, and removing an extra leaf reduces l. Thus it suffices to examine basic weights: leaf weights 1, root weight h, and a,b weights each 1 or 2.

The complex has two columns by the residual root indicator (whether x_r is present). The differential d₀ on the interior edge ab preserves this indicator, whereas d₁ on root spokes decreases it by one. After taking d₀ homology in each column, the remaining differential goes from root-indicator 1 to 0; there can be no higher differentials because there are only two columns. Edge count increases by one under the boundary; at fixed weight, homological degree equals total weight minus edge count.

For weights (1,1) at (a,b), the interior differential pairs the state with neither triangle spoke nor ab with the state containing ab and no spokes. These two possibilities are paired by an invertible scalar, for every ordinary leaf subset with admissible root indicator. The remaining states correspond to the nonempty subsets of the two triangle spokes and arbitrary subsets of the ordinary l spokes. For these, each leaf or triangle vertex is represented by one factor, x_v or y_{rv}, according as its spoke is absent or present; put x_r first and these factors in a fixed vertex order. The d₁ operation of adding a root spoke then has a uniform sign after moving its new bracket to the same slot. It is the usual Boolean up operator on the nonempty-subset ideal I of a two-element set tensored with the full Boolean space on l elements.

Over characteristic zero the two-element ideal decomposes under up into a length-two string (a+b → 2ab), in degrees 1,2 with center 3/2, and a one-term string (a−b) in degree 1 with center 1. The ordinary Boolean_l algebra decomposes into sl₂ strings centered at l/2. Tensoring the strings and applying the elementary sl₂ decomposition gives strings centered at l/2+3/2 or l/2+1. For any adjacent degrees k,k+1, these centers cannot be strictly on opposite sides of the midpoint k+1/2, because their separation is only 1/2 and their centers are half integers. Up is injective below a string center, surjective above, and an isomorphism when the center is the midpoint. Therefore every adjacent-layer map has full possible rank. The two-column homology is concentrated in one edge degree. The (2,2) case follows by complementary exterior duality, which also complements the root weight and leaves weight 1 at every extra leaf.

For weights (1,2) at (a,b), the ab differential pairs the state with only the b-spoke and no ab to the state with just that spoke and ab. The two unpaired types are A: both spokes and no ab, and B: ab but no spokes. The d₁ on d₀-homology preserves each type and is only ordinary-leaf up: adding a new triangle spoke from B lands in the paired subspace, hence contributes zero on d₀-homology; A has no new triangle spoke. At root weight h, in type A the ordinary-subset degrees h−3→h−2 have total edge degrees h−1→h; in type B degrees h−1→h have total edge degrees h→h+1 (including the fixed edge ab). Interpret out-of-range binomial coefficients as zero. Each Boolean up map has full rank.

For l≤3, the two cokernels cannot both be nonzero: A requires h≥2, while B requires h≤floor(l/2)≤1. The two kernels cannot both be nonzero: A requires h−3≥ceil(l/2), while B requires h−1≤l, giving an impossible inequality ceil(l/2)+3≤l+1. A kernel and B cokernel are also incompatible by the same bounds on h. The only remaining way for both types to have homology is A cokernel and B kernel, both at total edge degree h. Thus granularity holds at every weight. The (2,1) case exchanges a,b.

For l=4 and mixed weights (1,2), take h=2. Type A ordinary degrees −1→0 give a one-dimensional cokernel at edge degree 2. Type B degrees 1→2 give a two-dimensional cokernel at edge degree 3 (the Boolean map has rank 4 from dimension 4 to 6). Hence the graph is nongranular. Every l>4 contains this graph as an induced subgraph. This establishes exactly l≤3.

## 3. Three obstructions

**Bowtie.** Take root weight 3 and the four other weights all 1. As above first take homology for the two disjoint interior triangle edges. This removes the states in which one triangle has no root spoke, pairing those with its interior edge. Each triangle leaves the nonempty ideal I on its two root spokes. The remaining boundary is the Boolean up operator on I⊗I between degree 2 and degree 3. The uniform root-spoke sign follows by the fixed slot convention above. In the string decomposition I=A⊕B with A centered at 3/2 (degrees 1,2) and B centered at 1 (one term), B⊗B supplies a degree-2 kernel. A⊗A decomposes into a length-three string and a singleton at degree 3, supplying a degree-3 cokernel. With only two root columns both survive. Two edge degrees occur.

**Diamond with two leaves at the degree-three root.** Let other diamond vertices a,b,d with ab absent, and leaf names u,v. Give all vertices weight 1. Valid edge sets are matchings. There are seven edges, namely ra,rb,rd,ru,rv,da,db, and six disjoint pairs. The graph of disjointness of the seven edges is a 4-cycle between {da,db} and {ru,rv}, with an additional leaf rb at da and ra at db, and isolated vertex rd. The complex has dimensions 1,7,6 at matching sizes 0,1,2, no larger matching. The first boundary has rank one with all entries ±1. Rescale single-edge generators to make these entries 1. Since d²=0, every row for a disjoint pair has two opposite coefficients; the next boundary is the transpose of the oriented incidence matrix of this disjointness graph. Its rank is 7−2=5. The two upper degrees consequently have homology dimensions 7−1−5=1 and 6−5=1. This is nongranular.

**K4 with two leaves at its root.** Use root weight 4, weight 2 on the other three clique vertices, weight 1 on the two leaves. Again use the two residual-root columns and first take interior K3 homology. If k of the three clique spokes are selected, the interior weights are 1 on these k vertices and 2 on the others. For k=0,1,2,3 respectively, the nonzero interior homology has unique interior edge degree 2,2,1,1 and dimension 2,1,1,2. These ranks follow directly from the three-edge triangle complex: for all 2, edge layers 2 (dimension 3)→3 (1) with rank 1; for weights 1,2,2 edge layers 1 (1)→2 (2) with rank 1; for 1,1,2 edge layers 1 (2)→2 (1) with rank 1; for all 1 edge layers 0 (1)→1 (3) with rank 1.

Total spokes in the root-indicator-1 source are 3 and in the target are 4. Count choices of the k clique spokes and the remaining ordinary spokes:
     
| column | k | total edge degree | dimension |
|---|---:|---:|---:|
|source|1|5|3|
|source|2|4|6|
|source|3|4|2|
|target|2|5|3|
|target|3|5|4|

The only possible boundary has degree 4→5 from an eight-dimensional source to a seven-dimensional target, hence a nonzero kernel; the three-dimensional degree-5 source has no target at degree 6. Both survive the two-column spectral sequence. Thus the graph is nongranular without any further matrix computation.

## 4. K4 or diamond with a single leaf: finite rank certificates

For these remaining five-vertex graphs write labels (r,a,b,c,l)=(0,1,2,3,4). In the K4 case the lexicographically ordered edges are (0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,3), with successive bit values 1,2,4,8,16,32,64. In the diamond case remove (1,2) and reassign continuous successive bit values. Enumerate the basis in each edge-count layer by masks in increasing order, admitting exactly those F for which every residual μ_v−deg_F(v) is zero or one. As in CommonNeighborObstructionAndMultipartite.md, the entry for adding edge uv is zero unless both residual vertices are present, and otherwise is the exterior sign

    (−1)^(pos_X(u)+pos_X(v)+1+|X|−2+#{f∈F : f<uv}).

This specifies all finite matrices. Under vertex exchanges and complementary exterior duality one need only test the following basic weights: leaf fixed to 1, root 1 or 2, K clique vertices sorted or diamond a≤b. Nonbasic weights remove one vertex by the fixed-wedge lemma and thus reduce to a subgraph on at most four vertices; these are granular (every induced subgraph of a cograph is a cograph). In the tables, j:d denotes layer dimension and j[rows; columns; determinant] exhibits a nonzero square minor of d_j, with row/column indices one-based and listed in their indicated order. A dot separates indices. The listed minors have size the smaller of the adjacent dimensions; hence prove maximal rank. For three layers both extremes are eliminated. A row with a single layer is automatically granular.

### K4 plus a leaf

```
11111 0:1 1:7 2:6 0[1;1;-1] 1[5.3.1.4.2.6;1.2.3.4.5.6;-1]
11121 1:3 2:8 3:1 1[1.2.5;1.2.3;-1] 2[1;4;1]
11131 2:3 3:2 2[1.2;1.3;-1]
11221 1:1 2:8 3:4 1[3;1;-1] 2[1.3.2.4;1.2.6.7;1]
11231 2:2 3:4 2[1.2;1.2;-1]
11331 3:2
12221 2:6 3:10 4:1 2[2.1.3.4.5.7;1.2.3.4.5.6;1] 3[1;3;-1]
12231 2:1 3:7 4:2 2[3;1;-1] 3[1.2;1.6;1]
12331 3:3 4:3 3[2.1.3;1.2.3;1]
13331 3:1 4:4 3[1;1;-1]
21111 1:4 2:12 3:3 1[1.2.3.4;1.2.3.4;2] 2[3.2.1;4.5.6;1]
21121 1:1 2:10 3:8 1[1;1;-1] 2[5.2.4.1.3.7.8.6;1.2.3.4.5.6.7.8;-1]
21131 2:2 3:6 4:1 2[1.3;1.2;1] 3[1;2;-1]
21221 2:7 3:14 4:2 2[1.2.3.5.6.7.8;1.2.3.4.5.6.7;-2] 3[1.2;2.4;1]
21231 2:1 3:8 4:4 2[2;1;-1] 3[2.1.4.3;1.4.5.6;-1]
21331 3:3 4:4 3[1.2.3;1.2.3;-1]
22221 2:3 3:18 4:10 2[1.4.10;1.2.3;-1] 3[4.1.3.7.2.9.6.10.5.8;1.2.3.4.6.7.8.9.12.13;1]
22231 3:8 4:12 5:1 3[1.2.3.4.5.6.7.8;1.2.3.4.5.6.7.8;2] 4[1;2;1]
22331 3:2 4:10 5:3 3[2.5;1.2;1] 4[1.3.2;1.4.7;-1]
23331 4:7 5:6 4[3.2.1.4.5.6;1.2.3.4.5.6;-1]
```

### Diamond plus a leaf

```
11111 0:1 1:6 2:4 0[1;1;-1] 1[3.1.2.4;1.2.4.5;-1]
11121 1:3 2:7 3:1 1[2.1.4;1.2.3;1] 2[1;3;1]
11131 2:3 3:2 2[1.2;1.3;-1]
11211 1:2 2:4 1[1.2;1.2;1]
11221 1:1 2:6 3:2 1[2;1;-1] 2[1.2;1.5;1]
11231 2:2 3:3 2[2.1;1.2;1]
12211 2:2
12221 2:3 3:3 2[2.1.3;1.2.3;1]
12231 2:1 3:4 2[1;1;-1]
21111 1:4 2:10 3:2 1[1.2.3.4;1.2.3.4;2] 2[2.1;4.5;1]
21121 1:1 2:9 3:7 1[1;1;-1] 2[4.1.3.2.6.7.5;1.2.3.4.5.6.7;1]
21131 2:2 3:6 4:1 2[1.3;1.2;1] 3[1;2;-1]
21211 1:1 2:7 3:4 1[1;1;-1] 2[2.1.4.3;1.3.4.5;-1]
21221 2:6 3:10 4:1 2[1.2.3.4.5.6;1.2.3.4.5.6;2] 3[1;2;-1]
21231 2:1 3:7 4:3 2[2;1;-1] 3[1.3.2;1.4.5;-1]
22211 2:3 3:4 2[1.2.3;1.2.3;1]
22221 2:2 3:9 4:3 2[1.4;1.2;1] 3[1.3.2;1.3.6;1]
22231 3:6 4:6 3[3.2.1.4.6.5;1.2.3.4.5.6;2]
```

All determinants are nonzero over C, with possible uniform sign changes under a different boundary sign convention. Thus these two graphs are granular. Together Sections 1–4 and Künneth prove the stated full classification.

## Scope and priority

This is a complete characterization for cographs, not a complete characterization of arbitrary granular graphs. The explicit small matrices are exact rank certificates, not an extrapolation from finite graph enumeration. The structural reduction and obstruction analysis apply to arbitrarily large cographs. The original source, the actual WRS and relevant public indexes were checked for the source and granularity terminology; no matching prior cograph classification was located, but no priority claim is made.
