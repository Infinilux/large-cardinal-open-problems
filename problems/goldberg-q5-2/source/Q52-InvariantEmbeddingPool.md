# Q5.2: invariant rank-embedding pools for local cofinality witnesses

**Status:** mathematical route assessment. The needed simultaneous invariant embedding pool has not been constructed. This note does not claim a new Lean proof or an answer to Q5.2.

The checked local product criterion is in [Q52-SVC-Criterion.md](Q52-SVC-Criterion.md). This note explores a different way to obtain the same underlying small-local-fiber conclusion by using Q5.1's already verified uniform Scott bound for eventual rank-Berkeley-full parameters.

## 1. A genuine fullness mechanism, if a common fixed-point family is available

Fix a high regular measured ordinal δ, an actual normal uniform ultrafilter U, and a U-large set S on which cf(a) = γ < a. Fix a sufficiently large limit rank β containing these parameters and the relevant cofinality graphs.

Consider a single actual set E of restrictions of higher rank self-embeddings to Vβ, all fixing δ and γ. It must have the following features:

- for arbitrarily high ranks and arbitrarily high critical points below the rank Berkeley cardinal, one can take a higher embedding k fixing the relevant parameters, with k restricted to Vβ belonging to E;
- these sufficiently high embeddings satisfy k(E) = E;
- the common fixed ordinal set of E is cofinal in a for U-almost every a ∈ S.

In the case γ < λ, use embeddings with critical point above γ. Let Pₐ consist of all actual increasing γ-cofinal graphs in a whose values are fixed by every element of E. This uses Separation on the set of cofinal witnesses, not a simultaneous choice of one witness for each a.

The common-fixed-point assumption ensures that Pₐ is nonempty: starting with one cofinal graph at that a, construct a strictly increasing cofinal sequence of common fixed ordinals by least-ordinal recursion. At an index i < γ the earlier values are bounded below a by the actual cofinality of a.

For such an a and an applicable higher k fixing a, δ, γ, E and the defining data, elementarity gives k(Pₐ) = Pₐ. Every f ∈ Pₐ is fixed by the restriction of k, because k fixes each index below γ and every value of f. Thus k(Pₐ) = k″Pₐ. This is **actual fullness**, not merely a fixed individual witness or the existence of one low-complexity subset.

With these high embeddings supplied on every sufficiently large rank, Q5.1's uniform Scott theorem gives one bound on equinumerous representatives of these local fibers, independent of a. The checked Q5.2 witness-pool obstruction then contradicts their being large enough to surject onto a.

Two limitations are essential.

* Fixing the ordinal γ is not fixing each index below γ. If k fixes all values of a strictly increasing f : γ → a and k(f) = f, then f(k(i)) = k(f(i)) = f(i), so k(i) = i for all i < γ. In particular this pointwise-fixed-graph construction does not extend to γ ≥ λ with crit(k) < λ. Passing to the cofinal range of f does not cure this if the range is both invariant and pointwise fixed, because its increasing enumeration is unique.
* The embedding set E itself **cannot** be full under the particular k whose restriction belongs to it and which fixes E as a set. If it were, e = k restricted to Vβ would equal k(e₀) for some e₀ ∈ E. The critical point of e would then be k(crit(e₀)). But the critical point of k is not in k's ordinal image. Thus the same capture embedding cannot be used to apply the Q5.1 fullness bound to E itself; an independent small representation of E or another quantity controlling its images is needed.

## 2. The exact obstacle: simultaneous point-image boundedness

For an actual global family E fixing δ and γ as ordinals, it is enough that every point-image set O_b = {e(b) : e ∈ E} is bounded below δ, for each b < δ.

Let F(b) be a canonical strict upper bound of O_b. The closure points below δ of F form an ordinary club C. For a ∈ S ∩ C and e ∈ E, e″a ⊆ a. Since cf(a) = γ and e(γ) = γ, e″γ is cofinal in γ and hence e″a is cofinal in e(a). Thus e(a) = a. As S ∩ C is U-large and therefore unbounded, its ordinary accumulation club gives U-almost every a with the common fixed points cofinal below a. No assumption that the full Fix(e) is an ordinary closed set is used. Conversely, an unbounded set of common fixed ordinals immediately bounds every O_b, by taking a common fixed ordinal above b.

A failure of common closure on a U-large subset yields a fixed unbounded-orbit witness b < δ. Indeed if some qualifying e moves a ∈ S, it must take some b < a to at least a, by the same cofinality calculation. The possible b are ordinals in an internally definable nonempty set. Taking the least b and applying normality makes it constant on a U-large subset, so its image set O_b is unbounded in δ.

Goldberg 2.24 can provide a uniformly Scott-small subfamily hitting the critical-threshold requirements; the small-family intersection lemma can then arrange simultaneous fixed points for that subfamily. But no proof says that this chosen subfamily is invariant under the requisite higher embeddings, or that their restrictions belong to it. Taking all compatible restrictions restores the definability/invariance prospect but loses the small-family bound. Taking all minimum-Scott-rank hitting pools likewise may enlarge the union. Replacing the family by its set of critical points loses the actual image sets O_b.

## 3. Extension cutoffs and why the proposed recursion does not yet terminate

A useful attempt is to let E∞ be those Vβ restrictions that have extensions at arbitrarily high ranks fixing the specified base parameters. Since the restrictions form a set, for each restriction not in E∞ there is a least ordinal bound above which no such extension exists. Replacement gives a common bound H₁. For each restriction in E∞, a least witnessing extension height above H₁ exists, and Replacement bounds these heights by H₂. Thus the global extension property can be replaced, for this specific restriction set, by an actual bounded-height test.

One can also arrange correctness for these unbounded-extension tests along rank clubs: for each e ∈ E∞, consider the class of its extension heights and take their common accumulation ranks, together with the uniform cutoff for excluded e. A proper formal construction must code the specific predicates and verify their rank absoluteness; a high Vα cannot simply be assumed correct about arbitrary truth. On those high ranks an embedding fixing the bounded defining data preserves the restriction set. But one cannot infer that **every** restriction in E∞ has arbitrarily high extensions also fixing the newly added cutoffs. Iterating an embedding to fix those ordinals can change its restriction to Vβ.

One suggested repair is a normalized transfinite recursion. At stage i take an unboundedly extendible restriction family Eᵢ on a specified rank club Cᵢ, form the least bᵢ with unbounded image set if it exists, and strengthen the next rank club to ensure the previous unbounded-extension predicate and its least marker are locally correct. For a higher embedding fixing the stage i, the correctly defined prior sequence of bⱼ is invariant as a graph. When i < δ, its supremum Bᵢ lies below δ, and the higher embedding fixes Bᵢ. Thus a new unbounded-orbit marker would have to exceed Bᵢ. This suggests a monotone sequence of obstacles, but it is not a termination proof. A strictly increasing sequence of markers can have length δ and supremum δ. A high embedding fixing δ need not fix all its indices, and may move bᵢ to b_{k(i)}. Requiring all indices to be fixed is impossible for critical points below λ < δ. A Scott/critical-point bound forcing earlier termination has not been obtained.

**Remaining precise mathematical demand:** obtain bounded O_b for an invariant restriction family that contains the higher embeddings' restrictions, or build a different actual local pool with genuine full closure. The available wellordered collection theorem alone does not provide either. See Goldberg, [Measurable cardinals and choiceless axioms](https://arxiv.org/pdf/2106.05916), §§2.2, 2.5, 4.2–4.3; especially Lemma 2.11, Theorems 2.9 and 2.24, and Lemma 4.6.
