# Isometries of compact subsets with the left Hausdorff distance

**Candidate answer to Sağlam–Ohshika–Papadopoulos–Eyidoğan, *Convergence-Symmetric Metric Spaces*, [Question 8.18](https://arxiv.org/html/2606.16402v1#S8), arXiv:2606.16402v1.** We characterize the isometry group for the full nonempty compact-set hyperspace, in fact for every metric base space, address the proposed Finsler interpretation under the paper's own definition, and construct explicit directed geodesics in its listed proper geodesic base spaces. We do not claim an exhaustive classification of every geodesic path for all hyperspaces.

For a symmetric metric space (X,d), write K(X) for its nonempty compact subsets and use the directed left Hausdorff distance
    h(A,B)=max_{a∈A} d(a,B).
This equals the definition via neighborhoods in the source. Its symmetrization H(A,B)=max(h(A,B),h(B,A)) is the ordinary Hausdorff metric.

## 1. Every directed isometry is induced by a unique base isometry

**Theorem.** The natural map Isom(X,d)→Isom(K(X),h), f↦(A↦f[A]), is a group isomorphism. Here isometry means bijective distance-preserving map, with the directed distance preserved in its ordered arguments.

Because compact sets are closed,
    h(A,B)=0 iff A⊆B.
Every bijective directed isometry F of K(X) is therefore an automorphism of the inclusion partial order. Its minimal nonempty elements are exactly singletons. Consequently there is a unique bijection f:X→X with F({x})={f(x)}. Preserving h between two singletons gives
    d(f(x),f(y))=h(F({x}),F({y}))=h({x},{y})=d(x,y),
so f is an isometry. For every A,
    x∈A iff {x}⊆A iff F({x})⊆F(A) iff f(x)∈F(A).
Surjectivity of f gives F(A)=f[A]. Conversely any base isometry sends compact sets to compact sets and preserves the distance formula. Composition is respected, proving the claim.

For the specific spaces in the question this gives the Euclidean isometry group E(2) (translations and orthogonal transformations), O(3) for the sphere with its usual geodesic metric, and the full hyperbolic plane isometry group Isom(H²), including orientation-reversing isometries.

## 2. The proposed Finsler interpretation fails under the source definition

For distinct x,y∈X we have
    h({x},{x,y})=0,    h({x,y},{x})=d(x,y)>0.
Consequently h is not a separating distance in each direction, is not convergence-symmetric, and cannot be the Finsler distance defined by the source's §§6.1–6.2: its positive-definite tangent norms induce a separating metric satisfying Busemann's axiom, as noted there. Thus the Finsler conjectural interpretation in Question 8.18, on the full compact-set hyperspace, is false in those definitions. Allowing a degenerate gauge that measures only growth of certain sets would be a different notion and is not asserted here.

## 3. A directed constant-speed interpolation in any proper geodesic space

Define the closed r-neighborhood N_r(A)={x:d(x,A)≤r}. Let X be proper geodesic (such as the Euclidean plane, sphere or hyperbolic plane). For any A,B∈K(X) put a=h(A,B), D=max(a,h(B,A)). Define, for 0≤t≤1,
    K_t=N_{tD}(A) ∩ N_{(1−t)a}(B).
These are compact by properness. K₀=A, K₁=B. They are nonempty because for every x∈A one may choose a nearest b∈B and take an appropriate point on the geodesic from x to b (distance at most a) at fraction t; it lies in both neighborhoods.

For s≤t and x∈K_s choose a nearest b∈B. Move toward b along a geodesic for distance min((t−s)a,d(x,b)), reaching y. Then d(y,B)≤(1−t)a and
    d(y,A)≤sD+(t−s)a≤tD.
Hence y∈K_t and d(x,y)≤(t−s)a, giving h(K_s,K_t)≤(t−s)a. The triangle inequality and the endpoints force equality:
    a=h(A,B)≤h(A,K_s)+h(K_s,K_t)+h(K_t,B)
       ≤sa+(t−s)a+(1−t)a=a.
In particular
    h(K_s,K_t)=(t−s)h(A,B).
For a>0 this is a directed constant-speed geodesic in the ordered-equality sense of the paper's Definition 7.8. For a=0 it is a degenerate zero-speed ordered interpolation, not a positive-speed geodesic. The sets may jump in the **symmetric** Hausdorff metric, so this does not imply a usual continuous Finsler geometry. Indeed if A={x}, B={x,y}, x≠y, then any zero-speed directed interpolation must be nested, with A⊆K_t⊆B; a continuous symmetric-Hausdorff path between these two different elements of a two-element collection is impossible.

In the case a≥h(B,A), continuous interpolations do exist: let C_t be the set of all values at time t of constant-speed minimizing geodesics from some x∈A to y∈B with length at most a. Every x and every y has a mate within a, so C₀=A and C₁=B. The family of geodesics is compact in the uniform topology (all remain in a fixed compact ball and are uniformly Lipschitz; use Arzelà–Ascoli), hence each C_t compact. Following the same geodesic supplies both directed distance estimates at most |t−s|a, and the endpoint argument gives the exact forward equality. Thus C_t is continuous for H.

## 4. Convex Euclidean endpoints

For compact convex subsets A,B of Euclidean space a particularly natural continuous interpolation is the Minkowski segment M_t=(1−t)A+tB. For s≤t and x=(1−s)u+sv with u∈A,v∈B choose a nearest v'∈B to u. The point y=(1−t)u+sv+(t−s)v' belongs to M_t by convexity of B, and
    ||y−x||≤(t−s)h(A,B).
Conversely for y=(1−t)u+tv choose u'∈A nearest v and use x=(1−t)u+(t−s)u'+sv in M_s. This gives the reverse directed estimate ≤(t−s)h(B,A). Applying the same endpoint triangle argument in each direction yields both exact distances, and hence H(M_s,M_t)=|t−s|H(A,B).

These results characterize the isometries requested, give a negative answer to the literal Finsler expectation, and provide explicit ordered or continuous geodesic classes under stated conditions.

## Provenance

The order structure comes directly from the source's distance definition, and the interpolation uses standard nearest-point/triangle-inequality geometry. Isometry groups of the ordinary symmetric Hausdorff metric and previously studied lamination subspaces are not being claimed as new. WRS, IIS, Hexagon, Transoperability and aiXiv actual indexes and author/latest-version checks did not locate this same full directed-hyperspace answer to the explicit question. Candidate answer pending outside review.
