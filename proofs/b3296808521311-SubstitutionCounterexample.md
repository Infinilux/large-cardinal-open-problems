# Strongly equistable graphs are not closed under substitution

**Literature audit (confirmed):** Zixuan He, [WRS-P007122-v1, 10 December 2026](https://worldresearchstate.com/research/papers/WRS-P007122/v/1/), already gave the same isomorphism type of 34-vertex auxiliary graph, weight relation, and 52-vertex substitution counterexample. The below proof, independently developed before locating that work, replaces its finite subset check with a structural cut-and-potential argument. Retained as an alternative nonenumerative proof, not counted as a new solution.

Source: Mahadev–Peled–Sun, *Equistable graphs*, J. Graph Theory 18(3) (1994), 281–299, conjecture as explicitly recorded open in Milanič–Trotignon [arXiv:1407.1670, §6](https://arxiv.org/abs/1407.1670) and the 2016 Cliques and Graph Classes workshop slides. We construct a strongly equistable graph whose substitution by K₂ at one vertex is not even equistable. An earlier identical counterexample was located in the subsequent literature audit, as credited above. Paper proof, external review pending.

A normal weighting of G is a nonnegative real vertex weight vector assigning sum 1 to every maximal independent set. Strong equistability means that for every nonempty vertex set S which is not maximal independent and every real γ<=1 there exists a normal weighting giving S weight different from γ. We shall use strictly positive weights, so the construction works with either convention.

## 1. Construct a cubic triangle-free graph H

Let B be the Heawood graph, the 14-vertex cubic incidence graph of the Fano plane (bipartite, girth six). Delete a vertex v, whose three neighbors are a,b,c. Add the edge e=ab to obtain H₁. Let D be the graph of the regular dodecahedron, cubic planar on 20 vertices, girth five with twelve pentagonal faces. Subdivide any one edge of D by a vertex w, obtaining H₂. Join c to w by the bridge f. The result H is a connected triangle-free cubic graph on 13+21=34 vertices. Indeed adding ab cannot form a triangle in B-v, since a,b had the same part and no common neighbor other than v by girth six. The Heawood deletion is connected as proved below.

We require the following property:

    Every nonempty proper vertex subset U such that H[U] is connected and bipartite
    and |δ_H(U)|<=3 consists of just one vertex.

### Cut properties of the constituent graphs

In B, a cut of size <=5 cannot have cycles on both sides. The smaller side has s<=7 vertices. If it contains a cycle, it contains a six-cycle (bipartiteness and girth), with no chord; if an extra vertex is present it can have at most one neighbor on the cycle, otherwise the shorter arc between two neighbors makes a cycle of length <=5. Thus the smaller side has at most s internal edges, and its cubic cut has size >=s>=6, a contradiction. A nonempty forest side with t vertices and k components has cut size t+2k by cubic degree sum. These facts also show B has no cut of size less than 3. In particular B-v is connected, since each component would have cut >=3 in B and the total available edges to v is 3. It has no bridge, since a bridge separation in B-v would require each side to have at least two of the original three v-neighbor edges in B to reach a cut of size at least 3. Hence H₁, formed by adding ab to B-v, has no bridge and is connected; it has an odd cycle because B-v contains an even a-b path.

In D, every proper nonempty cut of size <=3 has a singleton side. To see this, take a smaller side of at most 10 vertices. If one of its connected components contains a cycle, on s<=10 vertices its internal edge count is <=5(s−2)/3 by the planar girth-five bound. Its own boundary size is at least 3s−10(s−2)/3=(20−s)/3>3. Boundaries of distinct components on the smaller side are disjoint and are all part of the original cut, impossible. Otherwise the smaller side is a forest, and the same t+2k count forces t=k=1.

### Proof of the required property of H

A connected acyclic U in cubic H has cut size |U|+2, so it is a singleton if its cut size <=3. We now exclude connected induced bipartite U containing a cycle with cut size <=3.

If U lies in H₁, view the same vertices in B. Restoring v (outside U) and replacing the added edge e by the old incident edges changes its cut size by 2 when both a,b are in U, and by 0 otherwise (the f edge at c is replaced by cv). Thus δ_B(U)<=5. The induced graph B[U] is connected: otherwise the boundaries of at least two components each have at least three edges in B, totaling >=6. If both a,b are in U, their even-length path in B[U] along with e makes an odd cycle in H[U], contradicting bipartiteness. If they are not both in U then δ_B(U)<=3, and H[U]=B[U] in this case because e is not internal. U has a cycle, so the complementary side in B is a forest by the preceding cut lemma; its cut size <=3 forces it to be a singleton. This singleton must be v, contradicting that not both a,b are in U.

If U lies in H₂, replace the subdivided edge with the original edge of D and let U'=U minus {w}. Its cut in D has no more edges than the cut of U in H₂, hence <=3; a cycle of H₂[U] yields a cycle in D[U'] by contracting the subdivided segment if necessary. Thus U' is all of D or all except one vertex by the D cut lemma. Deleting one vertex destroys at most three pentagonal faces and subdividing one edge destroys at most two original pentagonal facial cycles. At least one of the twelve original facial five-cycles therefore lies intact inside U, contradicting bipartiteness.

Finally if U crosses f, its intersections U₁,U₂ with H₁,H₂ are connected and respectively contain c,w. The cut of U is the sum of its internal-constituent cuts. In particular the cut of U₂ within H₂ is <=3. If U₂ has a cycle, the preceding D argument, which needed only the internal cut bound, again supplies an intact odd cycle. Otherwise U₂ is a tree and its internal H₂ cut size is |U₂|+1>=2 (w has degree two within H₂ and every other vertex degree three). Thus the internal H₁ cut of U₁ is <=1. Since H₁ is connected and bridgeless, U₁ must be the entire H₁, which contains an odd cycle. This proves the required property in all cases.

## 2. Strong equistability of G = complement of line graph of H

Identify vertices of G with edges of H. Since H is cubic and triangle-free, maximal independent sets in G are exactly the three-edge stars of H: an independent set corresponds to pairwise intersecting edges; two intersecting edges force all additional edges incident to their common vertex unless a triangle occurs. Consequently normal weights are exactly weights on E(H) with all star sums one. In matrix notation let A be the unsigned vertex-edge incidence matrix: normal weight vectors x>=0 satisfy Ax=1. The constant vector x=1/3 is strictly positive.

For any nonempty edge set S with |S|<=3, we show that if its 0/1 indicator lies in the real row space of A, then S is a full star. Indeed there exist vertex potentials φ with
    
    φ(u)+φ(v)=1_S(uv) for every edge uv.

Among the twelve dodecahedral pentagonal faces at least ten survive the edge subdivision as original five-cycles, and at most three distinguished S-edges destroy at most six of these (each edge belongs to at most two facial cycles). Thus some odd five-cycle has all edge sums zero; alternating signs around this odd circuit forces its potentials to be zero. Since H is connected and each edge sum is integer (0 or 1), propagation makes every potential an integer.

Let P,N,Z be the positive, negative, and zero potential vertices. The sets P,N are independent (sums of two positive integers >=2 and sums of two negative integers <0), and N has no zero neighbors. Each component U of H[P∪N] is connected and bipartite. Since Z is nonempty, every such component is proper and has a nonempty boundary consisting of P-to-Z edges, all in S. Cubic degree summation over P∩U and N∩U shows this boundary has size 3(|P∩U|−|N∩U|), a positive multiple of three. There is at least one component because S is nonempty; since |S|<=3, there is exactly one component and its boundary comprises exactly S. The established cut property forces U to be a singleton, hence S is a full star.

Now let nonempty S not be a full star and let γ<=1. If |S|>=4, the uniform normal weighting gives S weight >=4/3, not γ. Otherwise the indicator of S is not in the row space of A. By elementary linear algebra it is not orthogonal to ker A, thus a real vector y with Ay=0 and nonzero sum over S exists. Perturb the uniform weighting by ε y with sufficiently small ε, preserving strict positivity and all star sums. Its S-weight varies nontrivially with ε and can be chosen different from γ. This proves strong equistability for G, without enumeration of subsets.

## 3. Substitution destroys equistability

Choose the bipartition of the Heawood graph with v on a seven-vertex side, so after deletion that side has six vertices and the a,b,c side has seven. Subtract the star-sum equations on the six-vertex side of H₁ from those on its seven-vertex side. Original Heawood edges cancel; e has both endpoints on the seven-vertex side and f exactly one. Therefore every normal weighting of G satisfies
    
    2x_e + x_f = 1.

Substitute K₂ for the vertex of G corresponding to e, i.e. replace e by two adjacent true twins e',e'' having its original external neighbors. Every maximal independent set of G containing e gives two maximal independent sets after substitution by choosing one twin or the other; those avoiding e remain maximal and avoid both twins. It follows that any normal weighting of the substituted graph gives the twins identical weights x_e, and contracting the twins into e yields a normal weighting of G. Consequently {e',e'',f} has weight 2x_e+x_f=1 under every such weighting. It is not an independent set because the twins are adjacent. The substituted graph thus cannot be equistable (and in particular cannot be strongly equistable, by taking γ=1). K₂ itself is strongly equistable: both singleton weights are forced one, and its only nonempty nonmaximal-independent subset has weight two. This is a counterexample to closure under substitution by two strongly equistable graphs, including the special operation of adjoining a true twin.

## Explicit adjacency descriptions

For a fully specified construction take B with vertices p_i,q_i (i modulo 7) and edges p_i q_i, p_i q_(i+1), p_i q_(i+3). Delete q_0, put a=p_0,b=p_6,c=p_4, and add e=p_0p_6. The six nonzero ordered differences from {0,1,3} are distinct modulo 7, proving no four-cycle; bipartiteness then gives girth at least six. Connectivity follows also from the paths p_i,q_(i+1),p_(i+1).

For D take u_i,v_i (i modulo 10), with edges u_i u_(i+1), u_i v_i, v_i v_(i+2). Subdivide u_0u_1 by w; add f=p_4w. This is the dodecahedral graph: embed u's on a decagon, even v's on an interior pentagon and odd v's on an exterior pentagon, joining each to its corresponding u radially. Its twelve pentagonal faces are these two v-pentagons and u_i,u_(i+1),u_(i+2),v_(i+2),v_i for all i. Girth is at least five, since a cycle crossing the layers needs at least two spokes, and a four-cycle crossing layers would require matching endpoints adjacent in both the u-cycle and a v-cycle, which have step lengths 1 and 2 respectively. The full H has 34 vertices and 51 edges, so G and its substituted graph have 51 and 52 vertices.

The original 1994 paper is [DOI:10.1002/jgt.3190180307](https://doi.org/10.1002/jgt.3190180307); the conjecture was still explicitly listed in the [2016 Cliques and Graph Classes workshop document](https://www.mate.unlp.edu.ar/~liliana/lawclique_2016/29.pdf#page=57). This structural proof does not depend on floating point, numerical linear programming or search.
