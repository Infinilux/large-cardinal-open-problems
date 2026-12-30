# Internal approachability at a regular successor without cardinal arithmetic

**Draft for independent review.** Let μ be a regular uncountable cardinal, λ=μ⁺, and H=H(λ). We prove in ZFC:

1. If AP_μ fails, there are stationarily many N∈[H]^μ that are internally unbounded but not ordinal-internally approachable. In particular they are ordinal-internally unbounded and not internally approachable.
2. If DSS(λ) holds, there are stationarily many N∈[H]^μ that are internally unbounded but not ordinal-internally club. In particular they are not internally club.

These are negative answers to both parts of Question 5.4 and to Question 5.5 of Hannes Jakob, *Cascading Variants of Internal Approachability*, [arXiv:2404.18571v2](https://arxiv.org/abs/2404.18571v2), and the [author's December 4, 2026 manuscript](https://hannesjakob.github.io/04CascadingIntApproach.pdf), §5. In the [older author-hosted draft](https://home.mathematik.uni-freiburg.de/jakob/04CascadingIntApproach.pdf) they are Questions 6.1–6.2. The paper's [JSL accepted manuscript record](https://doi.org/10.1017/jsl.2026.10298) is dated December 11, 2026. The first assertion removes the hypothesis λ raised to <μ equals λ from the indicated direction of Theorem 5.3, and consequently yields the ordinal equivalence together with the implication already proved there. The second assertion strengthens the already-known ordinal version of the forward implication (Theorem 5.2) to full internal unboundedness. We make no cardinal-arithmetic-free assertion in the converse directions of the full internal results.

## 1. A club of useful cuts along a given chain

Fix any club D⊆[H]^μ. Choose a sufficiently large regular Θ with H, D, μ, λ and all required fixed parameters in H(Θ). We construct a continuous increasing sequence ⟨M_i:i<λ⟩ of elementary submodels of H(Θ), each of size μ, such that μ⊆M_i, all fixed parameters are elements of M_i, M_i∈M_{i+1}, i∈M_{i+1}, and N_i=M_i∩H belongs to D.

Here is the club-lifting detail for the construction. Given any seed subset of H(Θ) of size at most μ, include μ and the fixed parameters, take a μ-sized elementary hull using a fixed Skolemization, and then enlarge the projection to H to some member of D. Include that chosen D member pointwise in the next elementary hull. Repeat ω times and take the union of the hulls. Its projection is the union of an increasing sequence of D members, so belongs to D, while the union remains elementary of size μ. At a successor stage use this construction with a seed containing M_i pointwise and also M_i and i as individual elements. At a limit i<λ take the union of preceding models. There are at most μ earlier stages, so both the size bound and club closure are maintained. Θ can be chosen larger than μ and |H|, so each M_i and each relevant projection and enumeration genuinely belong to H(Θ).

For every i, M_i∩λ is an ordinal below λ: if γ∈M_i∩λ has size μ, an enumeration of γ by μ belongs to M_i by elementarity, and all α<μ already belong to M_i; ordinals below μ are immediate. The set of limit δ<λ for which M_δ∩λ=δ is club. For example, take limit closure points of i↦sup(M_i∩λ)+1; continuity gives the inclusion M_δ∩λ⊆δ, while i∈M_{i+1} for every i<δ gives the other inclusion. We may also require δ>μ.

For any such δ with cf(δ)=μ, N_δ is *fully* internally unbounded, not only ordinal-internally unbounded. To see this, take x∈[N_δ]^{<μ}. Continuity and cf(δ)=μ put x inside N_i for some i<δ. Since M_i and H are elements of M_{i+1}, so is N_i=M_i∩H, and hence so is some enumeration t:μ→N_i. For some η<μ the image t[η] contains x, because μ is regular and x has size less than μ. Both t and η belong to M_δ; hence t[η] belongs to M_δ. Also t[η]∈H, since it is a collection of fewer than μ elements of H(μ⁺), and the transitive closure of the collection has size at most μ. Thus t[η]∈N_δ∩[N_δ]^{<μ}, as required. Intersecting this witness with λ defines a member of N_δ again (use λ∈M_δ), giving ordinal-internal unboundedness as well.

## 2. The AP failure direction: only enumerate the subsets seen by this chain

The union T=⋃_{i<λ}(M_i∩[λ]^{<μ}) has cardinality at most λ. Fix a length-λ sequence ⃗a of elements of [λ]^{<μ} enumerating T, allowing repetitions. This is an external bookkeeping sequence; we neither assume it lists all of [λ]^{<μ} nor ask any M_i to contain it. For each z∈T fix its first occurrence index c(z). The ordinal f(i)=sup{c(z)+1:z∈M_i∩[λ]^{<μ}} is less than λ, since each M_i has size μ. Intersect the fixed-point club above with the club of limit closure points of f, and call the result E.

It follows that, for every δ∈E, each z∈M_δ∩[λ]^{<μ} occurs as a_ξ for some ξ<δ: first z occurs in an earlier M_i by continuity, and then c(z)<δ by f-closure. This is exactly the local enumeration needed to test approachability.

Write E_μ^λ={δ<λ:cf(δ)=μ}. By [Shelah, *Reflecting stationary sets and successors of singular cardinals*, Lemma 4.4](https://shelah.logic.at/papers/351/), the ordinals of cofinality below μ belong to I[λ]. Since I[λ] is an ideal containing the nonstationary sets, failure of AP_μ implies E_μ^λ∉I[λ]. Therefore some δ∈E∩E_μ^λ is not approachable with respect to ⃗a; otherwise ⃗a and E would witness E_μ^λ∈I[λ]. Here δ is approachable with respect to ⃗a if it has a cofinal subset A of order type cf(δ) such that for every β<δ, A∩β occurs among the a_ξ with ξ<δ.

The model N_δ belongs to D and is fully internally unbounded by §1. Suppose that it were ordinal-internally approachable, witnessed by an increasing continuous sequence ⟨x_j:j<μ⟩ from [δ]^{<μ} whose union is δ and whose proper initial sequences belong to N_δ. Put A={sup x_j:j<μ}. Each supremum is below δ since cf(δ)=μ. They form a nondecreasing cofinal sequence, so the order type of their range is exactly μ. For every β<δ, take the first j<μ with sup x_j≥β. Then A∩β is exactly the set of suprema of the earlier x_k for k<j, including the empty-set case j=0. It is determined by the initial sequence ⟨x_k:k<j⟩∈N_δ, and, by elementarity, is an element of M_δ. Its cardinality is less than μ. The property of E gives A∩β=a_ξ for some ξ<δ. This contradicts the selection of δ.

Finally, full internal approachability of N_δ would give ordinal-internal approachability by intersecting each witness set with λ. Every initial segment of the projected sequence is definable in M_δ from the original initial segment and λ and has hereditary size at most μ, so is in N_δ. This proves the first assertion in all its stated forms.

## 3. The DSS direction: one common parameter

Write a disjoint stationary sequence on λ as ⟨S_δ:δ∈S⟩, where S⊆E_μ^λ is stationary and S_δ⊆[δ]^{<μ} is stationary. The sets S_δ are pairwise disjoint. Include the sequence as one of the common parameters in the construction of §1. Pick any δ∈S on the fixed-point club for that chain. Then N_δ∈D is fully internally unbounded.

If N_δ were ordinal-internally club, N_δ∩[δ]^{<μ} would contain a club, which must intersect S_δ. Pick x in this intersection. In H(Θ) the sequence and x determine δ uniquely as the sole index γ with x∈S_γ, by disjointness. By elementarity δ∈M_δ∩λ, contradicting M_δ∩λ=δ.

Full internal clubness would imply ordinal-internal clubness here. Indeed, inside a club of small subsets of N_δ choose a continuous increasing cofinal chain of length μ by extending along an enumeration of N_δ. Its projections to λ form a continuous increasing cofinal chain in [δ]^{<μ}, whose range is club (discard repetitions if necessary). Each projected member remains in N_δ by elementarity and hereditary size. This proves the second assertion.

In both arguments D was arbitrary, establishing the claimed stationarity. The club-of-cut construction and the internal unboundedness argument are shared; the two exclusions use, respectively, the locally enumerated ordinal initial segments and the disjointness of the stationary families.
