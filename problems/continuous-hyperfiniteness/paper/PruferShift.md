# A continuously hyperfinite full shift of an infinite group

**Source.** Jackson–Kang, *Continuous Hyperfiniteness*, [arXiv:2612.23502v1, Question 2.22](https://arxiv.org/html/2612.23502v1#S2.SS3), asks whether Theorem 2.20 holds for all countably infinite discrete groups. The theorem states that if a group has an infinite-order element, no finite G-clopen equivalence relation on a subset of its full shift 2^G can contain the constant-one configuration in its field. We answer Q2.22 **negatively**, and in fact construct a continuously G-hyperfinite full shift for a countably infinite group. We also strengthen the positive nonexistence direction to every non-locally-finite countable group.

## 1. The Prüfer group construction

Fix a prime p and let G=C_{p^∞} be the Prüfer p-group. Let H_n be its unique subgroup of order p^n, n≥0; H_0={e}, and G is their increasing union. Use the shift action (g·x)(h)=x(g^{-1}h) on 2^G. In the original terminology a relation is G-clopen if for every g the set of x satisfying x E (g·x) is clopen. Finite means each equivalence class is finite, not necessarily with a uniform bound.

For k≥0 and a nonconstant configuration x define

    n_k(x) = min{n>k : x restricted to H_n is nonconstant},
    [x]_{E_k} = H_{n_k(x)-1} · x.

For a constant x define [x]_{E_k}={x}. The minimum exists for every nonconstant x because the H_n exhaust G.

**Equivalence.** If n=n_k(x), translation by H_{n−1} preserves nonconstancy on H_n. If n>k+1 it also preserves constancy on H_{n−1}, hence on all earlier H_i. If n=k+1 there are no earlier indices in the definition. Thus n_k is constant on the indicated finite orbit, and these orbits define an equivalence relation on all of 2^G; it is a subrelation of the full shift orbit relation.

**Clopenness.** Let g have exact order p^j, j≥0. If j≤k then g∈H_k⊆H_{n_k(x)−1} for all nonconstant x, and the constant x are fixed by g; the g-section is all of 2^G. If j>k then we claim

    x E_k (g·x)  iff  x restricted to H_j is constant.

For constant x both sides hold. For nonconstant x, if j<n_k(x), the section condition holds by inclusion of g in H_{n_k(x)−1}, and the restriction is constant since j>k. If j≥n_k(x), suppose g·x=h·x for some h∈H_{n_k(x)−1}. Then h^{-1}g has order p^j: multiplying an element of order p^j by one of strictly smaller order cannot decrease its order in this group. It generates H_j. Consequently x is invariant under all translations by H_j and is constant on H_j, contradicting nonconstancy on H_{n_k(x)}. This proves the claim. The right-hand condition is a clopen cylinder on finitely many coordinates.

Therefore E_0 alone is a finite G-clopen relation with field 2^G, containing the constant-one configuration, answering Q2.22 negatively.

**Stronger continuous hyperfiniteness.** For each nonconstant x, n_k(x) is nondecreasing in k and at least k+1. Hence E_k⊆E_{k+1} and H_k·x⊆[x]_{E_k}. The constant configurations have singleton shift orbits as well. Since the H_k exhaust G, the increasing union of E_k is precisely the full orbit relation. This witnesses continuous G-hyperfiniteness as defined in Definition 2.6(1).

## 2. A stronger obstruction for non-locally-finite groups

Let G contain an infinite finitely generated subgroup L with finite symmetric generating set S. For h∈L let δ_h be the configuration which is zero at h and one everywhere else. These configurations are distinct; as h escapes finite subsets, δ_h tends to the constant-one configuration.

Suppose a finite G-clopen equivalence relation E has constant-one in its field. For each s∈S the clopen set {x:x E (s·x)} contains constant-one, and therefore contains δ_h for all but finitely many h∈L. Remove a finite set of bad vertices from the Cayley graph of L so that on every remaining edge h--sh the configurations δ_h and δ_{sh} are E-equivalent. The infinite connected locally finite Cayley graph has an infinite connected component after removing finitely many vertices: if the removal is nonempty, every surviving component touches one of finitely many incident boundary edges of the removed set, so there are only finitely many components. The infinite component provides infinitely many distinct configurations in a single E-class, a contradiction.

Consequently the obstruction holds whenever G is not locally finite, extending Theorem 2.20 beyond groups with infinite-order elements. This does not classify all locally finite groups.

## 3. Source and priority audit

The original arXiv preprint v1 (15 Dec 2026) lists Q2.22 explicitly; no newer version was found at the time of review. Proposition 2.18 concerns *free* actions of locally finite groups; the full shift above is not free, and finite subgroup orbit relations do not automatically have clopen sections. The construction explicitly resolves this obstruction. Author talks in 2025/2026 and the [EBL 2025 abstract](https://zibaassadi.wordpress.com/wp-content/uploads/2025/10/livro-de-resumos-ebl2025-final-2.pdf#page=150) address compact finitely generated cases, not this counterexample. An actual WRS answer/paper-index query, TruReTuring index, and searches of title, exact ID, Prüfer/quasicyclic group and G-clopen terms across WRS, TR, Hexagon, Transoperability and ordinary literature results found no directly matching earlier solution. This is a candidate paper proof, not a claim of worldwide priority. Q2.8's known general negative case is not counted again.
