# Graph Dowker complexes: failure of genus recovery, cycle-length bounds and landmark stability

**Source:** Aksoy et al., *Seven open problems in applied combinatorics*, Journal of Combinatorics 14(4) (2023), 559–601, [DOI 10.4310/JOC.2023.v14.n4.a8](https://doi.org/10.4310/JOC.2023.v14.n4.a8), [arXiv:2303.11464, pp.7–8](https://arxiv.org/pdf/2303.11464#page=7). We give answers to OP1.3(i),(ii) and OP1.4(ii), plus the sharp elementary weight-perturbation bound in OP1.4(i). All complexes below are those on the **finite vertex metric space**, as explicitly specified in Definitions 1.1 and 1.4; no assertion about sampling the continuous geometric realization of a graph is made. Persistence is over a fixed field, and all edge weights are positive, as required for the vertex metric.

## 1. Genus recovery is not always possible (OP 1.3(i))

Take the unweighted four-cycle G=C4, whose graph cycle rank is 1. Let W=V and choose any L⊂V, including every possible ε-net, with any ε. For 0≤α<1 all distinct graph vertices have distance at least 1, so the Dowker complex is discrete. For 1≤α<2, every triple of distinct vertices of the four-cycle has a common witness: it is the vertex in that triple adjacent to its other two vertices. Pairs also have common witnesses. Thus the complex on L contains its entire 2-skeleton (all subsets of size at most 3), whether or not it contains a 3-simplex, and has H_1=0. At α≥2 the metric diameter is reached; every subset of L is witnessed, again giving H_1=0. Consequently the degree-one persistence diagram is empty for every landmark selection and every scale, whereas the required cycle rank is one. No value of ε or choice of landmarks satisfies (i) on this graph. This also highlights the distinction between the source's statement about metric graphs and finite vertex metrics; the finite Dowker filtration need not detect all cycles, even using all vertices.

## 2. A cycle-length rather than graph-diameter bound (OP 1.3(ii))

In fact a bound holds without the genus-recovery assumption. For a connected weighted graph G choose a cycle-space basis of simple graph cycles C_1,...,C_b, over the persistence field. Let M be the maximum of their total weighted lengths, with M=0 for a tree. Let L be any ε-net of V, and W=V. We claim
```
d_B(PD_1(VR(G)), PD_1(Dow(V,L))) ≤ M/4+ε/2.
```
The same bound holds for diagrams restricted to an initial scale by truncating the lifetimes at that scale. In particular one can minimize M over graph cycle bases. The graph may have very long attached tree branches, so the bound need not track its extrinsic diameter.

For VR at parameter α, replace each oriented edge of an arbitrary 1-cycle by an oriented shortest graph path. Along this path every vertex is within α of its first point, and consecutive path vertices are within α of each other, so the fan of triangles based at the first point identifies the original edge and path modulo boundaries in VR_α. Replacing every edge yields a cycle in the graph chain group. It is a linear combination of the C_j. At scale M/2 the vertices of each C_j have pairwise graph distances at most length(C_j)/2, using the shorter of the two cycle arcs. They span a VR simplex and hence each basis cycle bounds. Therefore the inclusion H_1(VR_α)→H_1(VR_max(α,M/2)) is zero. All positive-length VR bars have lifespan at most M/2.

For Dowker, choose a map π:V→L fixing L with d(v,π(v))≤ε, possible because L is an ε-sample. For each oriented Dowker edge (l,l') at α choose a witness w and the concatenation of shortest paths l→w→l'. Every vertex along this walk is within α of w. Project the walk to L by π; all projected vertices are within α+ε of w and lie in one Dowker simplex at α+ε, so its projected chain is homologous to the original edge at that scale. Repeated vertices or collapsed edges cause no issue: use oriented chains, sending a collapsed edge to zero. Replacing every edge of a Dowker cycle by its unprojected walk gives a graph 1-cycle (endpoints cancel), whose π-projection is homologous to the original cycle. That graph cycle is a linear combination of the C_j. Every graph vertex on C_j is within M/2 of any fixed vertex on it, hence every projected landmark on it is within M/2+ε of that original vertex, which is an allowed witness. Each projected basis cycle consequently bounds at that scale. The simplices used by the projected chains are available at max(α+ε,M/2+ε), so the inclusion
```
H_1(Dow_α) → H_1(Dow_max(α+ε,M/2+ε))
```
vanishes. Every Dowker bar has lifespan at most M/2+ε. Finite filtrations eventually become simplices, so there are no essential H_1 bars. Matching all bars of both diagrams to the diagonal gives the stated bottleneck bound (the cost of matching a bar to the diagonal is half its lifespan). This proves the requested cycle-length/ε control even without (i).

The proof uses VR diameter threshold d≤α as in the source's Definition 1.1. For disconnected graphs, use the same argument separately in each component and the largest cycle length over components, if intercomponent distance is regarded as infinite.

## 3. Landmark-change homotopy criterion (OP 1.4(ii))

Let W⊂V be arbitrary and L,L' both ε-nets. Fix a scale α. Suppose
```
there is no d(w,l) in (α,α+ε] for w∈W, l∈L∪L'.
```
Then the two Dowker complexes at scale α have the same homotopy type. To prove this, let A=L∪L' and choose nearest-net maps π_L:A→L and π_{L'}:A→L', fixing the respective targets. For a simplex σ of Dow_α(W,A) witnessed by w, every image vertex satisfies d(w,π_L(l))≤α+ε and hence d(w,π_L(l))≤α by the hypothesis. Thus both σ and its image together form a simplex with the same witness. The map into L is simplicial, its composition with the inclusion is contiguous to the identity, and its restriction to L is the identity. This proves a homotopy equivalence with Dow_α(W,L); the other map gives the same for L'. Vertices with no witness can be omitted in this argument (under a convention including isolated ghost vertices, require also that the maps preserve them separately, or work with the actual simplices as in Definition 1.4). More generally the sufficient condition is the existence of the fixed-target maps π with N_α(l)⊂N_α(π(l)) for witness neighborhoods, which gives the same proof.

The ε-net condition alone does not ensure equal homotopy types: on the unit three-vertex path, W=V, ε=1, L={middle}, L'={two endpoints} are both ε-sparse samples, but for α∈[0,1) the complexes have respectively one and two isolated vertices.

## 4. Sharp elementary weight perturbation bound (OP 1.4(i), credited consequence)

Keep V,E,W,L fixed and change weights by at most δ=sup_e |ω'(e)−ω(e)|. In a graph with n vertices and positive weights, a shortest path can be chosen simple, hence uses at most n−1 edges. Comparing the two shortest paths gives |d_G(u,v)−d_G'(u,v)|≤(n−1)δ. The Dowker filtrations then admit identity maps shifted by (n−1)δ both ways. The usual algebraic stability theorem, already part of the known Dowker stability theory (Chowdhury–Mémoli 2018), yields d_B≤(n−1)δ in each dimension. This is sharp: on an n-vertex path with L=W the two endpoints, weights a versus a+δ with a>2δ produce a single finite H_0 bar with death changing by exactly (n−1)δ, and matching directly is cheaper than dropping to the diagonal. The upper bound itself is a direct application of known stability, not counted as a new original solution in the strict ledger.

## Audit

Source definitions and explicit numbered subquestions were checked in the 2023 article and arXiv. Related Dowker duality/stability and asymmetric cycle results are credited. The finite four-cycle obstruction, length/ε bound via projected graph chains, and explicit landmark gap condition were compared against actual WRS/AFTD/other indexes, IIS/Luminary and ordinary topic searches on 2026-12-27; no exact matching treatment was located in the bounded search. These are candidate proofs pending external review; no absolute priority claim is made.
**Priority audit update (2026-12-27).** A citing paper Choi et al., *Revisiting Link Prediction with the Dowker Complex* (PAKDD 2024), [DOI 10.1007/978-981-97-2253-2_33](https://doi.org/10.1007/978-981-97-2253-2_33), and its [JSM 2024 abstract](https://ww2.amstat.org/meetings/jsm/2024/onlineprogram/abstract.cfm?sid=2463&tid=2463-p3) explicitly mention Dowker stability and comparison with VR. Its full text was not yet accessible for checking precise bounds. The answers to 1.3(ii) and 1.4(ii) are held out of the strict novelty count pending this comparison. The proofs are retained for mathematical evaluation, and the generic stability implication in 1.4(i) is already excluded. The C4 obstruction concerns the different question of recovering cycle count from the finite metric.
