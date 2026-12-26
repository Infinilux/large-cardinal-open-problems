# A common-neighbor obstruction and the complete multipartite classification

**Candidate paper result; partial progress on Hanlon–Moon–Park [Problem 6.2](https://arxiv.org/abs/2612.37901).** We use the same complex and multigrading as the source. Over C, every granular graph is K_{2,3}-subgraph-free (inducedness is not required). Among complete multipartite graphs, exactly the graphs on at most four vertices, the stars, and the edgeless graphs are granular. This does not classify arbitrary graphs.

## 1. Obstruction

Let a,b have three distinct common neighbors 1,2,3. In the graph Lie algebra the vertex generators x_v have multidegree e_v, edge generators y_{uv}=[x_u,x_v] are central of multidegree e_u+e_v, and the homogeneous Chevalley–Eilenberg chain complex has basis x_X∧y_F for vertex sets X and edge sets F such that μ_v=1_X(v)+deg_F(v). The boundary replaces two vertex generators by their edge if present, with the exterior signs. Give all other vertices weight zero.

Set ε=1 if ab is an edge and 0 otherwise. Assign weights 2+ε to a,b and weight 1 to the three common neighbors. If ε=1, the edge ab must occur in every basis monomial: otherwise a,b require at least two cross edges each while the three other vertices have total capacity three. Remove this compulsory edge uniformly, leaving weights 2,2,1,1,1 on the cross-edge problem. Edges between two of the three common neighbors cannot occur: they consume two of the three available units, whereas a,b each require at least one cross edge. No other edges occur, including those touching weight-zero vertices.

First take ε=0. There can be either two or three cross edges. The six two-edge basis vectors are indexed by ordered distinct i,j from {1,2,3}, with k the unused vertex:
     
    x_a ∧ x_b ∧ x_k ∧ y_ai ∧ y_bj.

The six three-edge vectors consist of two types: two a edges and a b edge (with the remaining vertex generator x_b), or an a edge and two b edges (with x_a). Put all vertex generators before the a edges, then the b edges, and order edges within each group by the leaf label. Up to a common boundary convention sign the boundary of the displayed vector before sorting the edge groups is

    x_b ∧ y_ak ∧ y_ai ∧ y_bj
    + x_a ∧ y_ai ∧ y_bk ∧ y_bj.

In a row of the first type, swapping i and k in the source reverses the sign and leaves the target unchanged; in the second type swapping j and k does the same. Thus as a matrix the differential is the transpose of an oriented incidence matrix of the graph whose vertices are permutations (i,j,k) and whose edges are the transpositions (13),(23). It is a connected six-cycle; its incidence rank is 5 (over every field). The two adjacent chain degrees have dimension six and the complex has no other terms. Consequently H_5 and H_4 each have dimension one in this same multidegree. For ε=1 the fixed central wedge y_ab simply shifts both degrees by one and multiplies the boundary by an overall sign, giving the same obstruction.

This proves the claimed necessary condition, and in particular forbids every graph with a pair of vertices having at least three common neighbors. It strengthens an induced-obstruction argument.

## 2. Small complete graphs

For completeness, the classical homology decomposition for the free two-step nilpotent Lie algebra on n generators is
     
    H_h ≅ ⊕ S_λ(C^n),
      
where the sum is over self-conjugate partitions λ with at most n rows and h=(|λ|+r)/2, r the diagonal length. See Sigg, J. Algebra 185 (1996), 144–161, [original article](https://www.sciencedirect.com/science/article/pii/S0021869396903178), and the exposition in Grassberger–King–Tirao, [J. Algebra 254 (2002), §1](https://cds.cern.ch/record/422887/files/ext-2000-065.pdf). The torus weight is the graph multidegree. The distinct Frobenius arm lengths form a subset of {0,…,n−1}; hence |λ| equals the sum of r distinct numbers from {1,3,…,2n−1}. For n≤4 the total weight determines r: its parity is that of r; the largest one-term sum is 7, less than the smallest three-term sum 9; the largest two-term sum is 12, less than the four-term sum 16; the empty sum is zero only. Therefore any weight appearing in homology occurs in at most one homological degree. K_n is granular for n≤4; for n≥5 Section 1 excludes it directly.

## 3. The four-vertex diamond

We give a small exact rank certificate because this exceptional complete multipartite graph is not a tree, a cycle, or a complete graph. Let its vertices be a,b,c,d, with only ab missing. Number edges ac,ad,bc,bd,cd by bit values 1,2,4,8,16. For each multidegree μ and edge mask F there is exactly one possible residual vertex set X: μ_v−deg_F(v) must be zero or one and X is the set of vertices where it is one. List valid masks in increasing order in each edge-number layer. The boundary from layer j to j+1 adds an edge e=uv precisely when both endpoints are in X. For u<v in vertex order, the coefficient in the sorted exterior basis is, up to uniform convention,
     
    (−1)^(pos_X(u)+pos_X(v)+1+|X|−2+#{f∈F : f<e}),
     
where positions start at zero. This specifies every entry without computer search.

Basic weights are {1,2}²×{1,2,3}². Exchange a,b independently of c,d and use exterior duality μ↦(3,3,4,4)−μ. Indeed the top exterior monomial has that weight; contraction against it gives the perfect complementary pairing, with adjoint differentials up to sign (the Lie algebra is nilpotent, hence unimodular). This reduces the basic weights to ten listed below. Write j:[masks] for each basis layer. The following minors, with one-based row and column numbers, verify ranks over C. In every two-layer case the rank is the minimum dimension of its two layers. In every three-layer case both end layers have full possible outgoing/incoming rank, leaving homology only in the middle.

| μ | layers by edge count | successive ranks and witness minors (rows;cols;det) |
|---|---|---|
|1111|0:[0], 1:[1,2,4,8,16], 2:[6,9]|1 (1;1;−1), 2 (1,2;1,2;−1)|
|1112|1:[2,8,16], 2:[6,9,10,18,24]|3 (1,2,4;1,2,3;−1)|
|1113|2:[10,18,24], 3:[26]|1 (1;1;1)|
|1122|1:[16], 2:[6,9,17,18,20,24], 3:[22,25]|1 (3;1;−1), 2 (1,2;1,2;1)|
|1123|2:[18,24], 3:[22,25,26]|2 (1,2;1,2;−1)|
|1133|3:[22,25]|none|
|1211|1:[4,8], 2:[6,9,12]|2 (1,2;1,2;1)|
|1212|1:[8], 2:[6,9,10,12,24], 3:[14]|1 (2;1;−1), 1 (1;1;1)|
|1213|2:[10,24], 3:[14,26]|2 (1,2;1,2;1)|
|1222|2:[6,9,12,20,24], 3:[13,14,22,25,28]|5 (full matrix determinant 3)|

For the final row the full differential is
     
    [ 0  1 -1  0  0 ]
    [ 1  0  1  0  0 ]
    [-1  0  0  1  0 ]
    [ 0 -1  0  0  1 ]
    [ 0  0 -1  1 -1 ].
     
Its determinant is 3. All other rank witnesses are ±1 as indicated (a global sign convention does not affect this). Nonbasic weights have some vertex of weight zero or maximum deg(v)+1; weights outside the feasible range give zero complex. A zero weight removes that vertex and incident edges. At maximum weight all incident edges and x_v are compulsory; deleting these fixed wedges decreases each neighbor weight by one and identifies the remaining complex with the smaller induced graph, shifted in degree. No differential can consume the compulsory x_v because its incident edge wedge is already present. The smaller graphs have at most three vertices and are either complete graphs, stars, or disjoint unions of these, already granular. Thus the diamond is granular in characteristic zero.

## 4. Classification

The source and our earlier tree/cycle proofs establish granularity for stars, edgeless graphs, C4, and components of these families. Disjoint unions preserve granularity by the multigraded Künneth theorem. All complete multipartite graphs on at most four vertices fall into those families, the complete graphs of Section 2, or the diamond of Section 3.

For at least five vertices, if a part has size ≥2 and at least three vertices lie outside it, that part's two vertices have three common neighbors. If a part has exactly two vertices outside it, the two outside vertices have at least three common neighbors in that part. If all parts are singletons then the graph is complete and again the obstruction applies. The only unexcluded cases are a single part (edgeless) and one part with exactly one outside vertex (a star), and these are granular. This proves the stated complete multipartite classification.

## Status

The common-neighbor obstruction is an explicit arbitrary-size structural exclusion, not an experimental search. The finite diamond certificate is a complete check of its finite complex. These are sufficient for the full complete multipartite subclass, not for the general Problem 6.2. Classical complete-graph formula credited above; actual WRS, IIS, Transoperability and targeted public literature/AI index searches did not find an exact earlier answer to the new obstruction and classification, but this does not establish global priority. No external review or Lean verification yet.
