# An exact local balance criterion for pseudofinite forests

**Scope.** García, [A short note on the pseudofiniteness of regular graphs, §3](https://arxiv.org/html/2612.15720v1#S3), asks for neighborhood-counting criteria for finite approximation. We give a complete criterion in the acyclic bounded-degree case, including finite exceptional neighborhoods. The unrestricted cyclic case is not resolved. Esselstein–Winkler, [Building Graphs from Colored Trees](https://doi.org/10.37236/433), already study finite realization of prescribed acyclic neighborhood supports; the additional content here concerns exact finite multiplicities, simultaneous unbounded growth of all other multiplicities, and the retention of finite patches.

## 1. Criterion

Let G be a forest of maximum degree Δ<∞. For r≥1, let T be its finite set of realized rooted radius-r ball types and let k_t be the number of vertices of type t (write ∞ for any infinite number). For every port (root edge) in t form its color c=(a,b): delete the edge and take the rooted trees on the root and neighbor sides, respectively, truncated at depth r−1 from their respective roots. Both trees are determined by t. Write c*= (b,a) and m_{t,c} for the number of ports of color c in t.

Call an integer vector x balanced if

    Σ_t x_t m_{t,c} = Σ_t x_t m_{t,c*}       (c≠c*)
    Σ_t x_t m_{t,c} ≡ 0 mod 2                (c=c*).

**Theorem.** G is pseudofinite if and only if for every r≥1 the following two finite integer systems are feasible:

* A balanced nonnegative integer vector N with N_t=k_t whenever k_t<∞.
* A balanced integer vector D with D_t=0 whenever k_t<∞ and D_t≥1 whenever k_t=∞.

Moreover, if the systems at radius r are feasible, then for every M, every finite induced subforest P₀⊂G and any prescribed g≥2r+1, there is a finite simple graph H of maximum degree Δ, girth >g, containing an induced copy of P₀ with the original radius-r ball at each of its vertices, whose realized radius-r types are exactly T, with count k_t for every finite type and at least M for every infinite type (take M≥1).

This is a finite decision procedure at each radius: the first system is integer linear feasibility with parity constraints, the second is equivalently rational linear feasibility with D_t>0 on infinite types (clear denominators and multiply by two). The count data k_t are input, not claimed computable from an arbitrary presentation of G.

## 2. Necessity

If G is pseudofinite, then for each M≥1 there is a finite model of the conjunction of the following first-order statements true in G: degree at most Δ, no cycle of length ≤2r+1, every r-ball of a type in T, exactly k_t for every finite type, and at least M for every infinite type. The vector of counts in such a graph is balanced: each actual edge pairs precisely reciprocal ports. Take one such vector N; next choose M larger than every coordinate of N and take another vector N'. Then D=N'−N is balanced, zero on finite types and positive on infinite types.

## 3. Completion lemma

Fix r,M,g and a finite induced patch P₀. Enlarge the patch to the subforest P induced on P₀, all vertices of finite r-types, and all neighbors of vertices in either of these two sets. This is finite. If there are no infinite types then G is finite and serves as H. Otherwise use N+λD for a sufficiently large integer λ. Create that many labeled copies of each type, each with its ports, and embed P into these copies respecting vertex types. There are enough copies because finite types have their exact counts and infinite ones grow arbitrarily large. Match the ports for every edge of P using their actual incidences in G and mark these edges fixed.

Remaining ports can be matched arbitrarily with their reciprocal colors: the balance equations and self-reciprocal parities are preserved by deleting complete matched pairs. This constructs a finite multigraph with maximum degree Δ (loops count twice). A color occurring only finitely often in G occurs only at finite-type vertices, and all its ports are already matched fixed, since the patch contains all their neighbors. For any color of a free port, therefore, some infinite-type vertex has such a port. Its count grows without bound with λ, as does the number of nonfixed matched edges of its reciprocal color pair; there are only finitely many fixed ports. Choose λ so all these free color pairs have more than 2Δ(1+Δ+⋯+Δ^{g+1}) nonfixed edges, and so the multiplicity requirements above hold.

We remove all short cycles by switches preserving every port and every fixed edge. Here loops and double edges are cycles of lengths one and two. If ℓ≤g is the current shortest cycle length, choose an edge e=(u,v) of an ℓ-cycle that is not fixed (fixed edges form a forest). Choose a nonfixed edge e'=(u',v') with the same reciprocal color pair, oriented so u and u' have the same port color; both endpoints of e' can be taken at distance >g from both endpoints of e by the degree bound and the supply of edges. Replace e,e' by (u,v'),(u',v), matching the original ports. No new cycle of length ≤ℓ appears. Indeed, one using exactly one new edge would give an old short path between the distant pairs of endpoints. One using both new edges leaves, on deletion of these edges, two paths. If either connects distant pairs it is too long. Otherwise the paths join u to v and u' to v' respectively. Each with its respective removed edge forms an old cycle (a length-zero path at a loop is allowed), so both paths have length ≥ℓ−1 and the new cycle has length ≥2ℓ>ℓ. This also covers the loop and parallel-edge cases. At least the chosen shortest cycle disappears. Iteration decreases the number of cycles of current shortest length, never creates a cycle of that length or smaller, and eventually eliminates all cycles of length ≤g. The supplies of free edges by color pair are invariant throughout.

## 4. Correctness of the labels

Consider the nonbacktracking unfolding of the resulting port-labeled graph at a vertex. For any port, its actual half-tree in the unfolding, truncated to depth j≤r−1, is isomorphic to its declared root-side half-tree truncated to depth j. Induct on j: depth zero is immediate; at the next depth use all other ports at that vertex. By reciprocity their neighbor-side declarations coincide with the root-side declarations at the opposite ends. By induction these give their actual truncated branches. The original type t is a tree, so joining those branches at the root gives exactly the root-side declaration with the chosen port omitted. Using every port at a vertex now realizes its declared radius-r tree in the unfolding. Girth >2r+1 means that this unfolded ball maps isomorphically to the actual radius-r induced ball (any collision or additional boundary edge produces a cycle of length ≤2r+1).

Fixed edges are unchanged. At vertices of P₀, the assigned type is their original type in G. All ports at vertices of P₀ are fixed because P includes their neighbors, leaving no additional edge between two vertices of P₀. Thus the claimed finite graph and all its exact counts have been obtained.

## 5. Sufficiency and consequences

Hanf locality for structures of bounded degree states that for each first-order sentence, a radius r and finite threshold M suffice for agreement: each radius-r type has the same count in both structures, or both counts are ≥M. This applies to finite and infinite structures alike. The finite graph just constructed has these matching counts with G. Every sentence true in G therefore has a finite model, establishing pseudofiniteness.

If every realized r-type occurs infinitely often, the first system is vacuous (N=0); the entire test reduces to existence of a strictly positive rational solution to linear edge-balance equations. Normalize to sum one to obtain a positive rational distribution. For general forests the exact finite counts cannot be thrown away: the affine integer system retains the constraints on rare neighborhoods. The same proof works for any fixed finite vertex palette by retaining the labels in the rooted trees and matching reciprocal ports; in particular it also covers distinguished unary predicates. Arbitrarily large girth is imposed on finite approximants, not acyclicity itself.

The criterion differs from measure approximation in that every allowed local type must occur, every finite multiplicity is retained and no bad local types occur even at vanishing frequency. It also provides the finite-patch extension property above. A bounded literature check finds related neighborhood-support realizability in Esselstein–Winkler and [special cases of acyclic approximations in Markhabatov–Baissalov (2024)](https://mathizv.isu.ru/en/article?id=1513) and [regular trees in García–Robles](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/pseudofiniteness-and-measurability-of-the-everywhere-infinite-forest/89802A93035455837E256C83F4928A9B), but no matching multiplicity criterion. No global priority or peer-review claim is made.

**Internal v1.3 estimate:** K=3.9, A=4.5 (complete for the explicitly named bounded-degree acyclic family, not arbitrary regular graphs), I=4.4, D=4.0, T=4.5; adjusted A=4.41, total 4.24/5. Existing finite support realization is credited; the exact multiplicity criterion and fixed-patch realization are the claimed improvements.
