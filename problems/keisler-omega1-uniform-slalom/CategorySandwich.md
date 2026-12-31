# A cofinality bound for countable Keisler pairs and Goto's category question

**Result (paper proof, candidate).** In ZFC, `KT(ℵ₀) ⇒ non(𝓜) ≤ cov(𝓜)`. This answers the explicitly singled-out part of [Tatsuya Goto, *Keisler’s Theorem and Cardinal Invariants*, Question 6.1(2), p. 10](https://arxiv.org/pdf/2109.04438v3#page=10). Here 𝓜 is the meager ideal. No continuum hypothesis or forcing assumption is used. This strengthens [the existing manuscript, §4](PaperProof.md); it is not another proof of Q6.1(1), nor a characterization of KT.

The earlier manuscript transported a cover indexed by a cofinal family of functions. The additional observation is that **every family smaller than that cofinality is served by a single member of the cover**. This gives the other half of a cardinal inequality; merely having a cover of the right size would not suffice.

### 1. One pair of countable structures

In Goto's Definition 1.1, KT(ℵ₀) says that for each countable-language pair of countable elementarily equivalent structures there is a nonprincipal ultrafilter U on ω such that their ultrapowers by the *same* U are isomorphic. We first allow different nonprincipal U and V.

Let A have three disjoint sorts: points X=ω, finite sets F=[ω]^{<ω}, and sizes K=(ω,<). The extra relations are incidence and L(s,k), meaning |s|≤k. By compactness and downward Löwenheim–Skolem there is a countable elementary extension B of A in which k*∈K dominates all standard sizes: add the countable elementary diagram and the conditions k*>m (m∈ω). Enumerate the points of B without repetitions as y₀,y₁,… . For each m, let sₘ be the element of F in B incident with precisely y₀,…,yₘ. Such an element exists by transfer of the finite-set existence sentence for this external m+1; the same sentence with the bound L(sₘ,k*) holds because k* is nonstandard. Thus sₘ⊆sₘ₊₁ in the definable sense of inclusion. No one sₘ is required to contain all the points.

Suppose J:B^ω/V → A^ω/U is an isomorphism. Put P=(ω^ω/V,≤_V), the linearly ordered reduced power of the usual order, and δ=cf(P). The order has no maximum. For each p∈P choose a representative n↦p(n). In B^ω/V form

    tₚ = [n ↦ s_{p(n)}]ᵥ.

If p≤q then tₚ⊆t_q, by Łoś. Every tₚ has size at most the same constant [k*]ᵥ. Pick a natural-valued representative g₀ of J([k*]ᵥ) and set g(n)=max(1,g₀(n)). Represent J(tₚ) by a sequence Sₚ(n) of actual finite subsets of ω. At exceptional coordinates where |Sₚ(n)|>g(n), replace it by ∅. Łoś guarantees this does not change the represented element. The size bound is now pointwise. Inclusion when p≤q is only modulo U; no choice of representatives making all inclusions pointwise is asserted.

For each z∈ω^ω, express J⁻¹([z]ᵤ) in the point sort as [n↦y_{a_z(n)}]ᵥ, choosing a_z∈ω^ω. Then

    [a_z]ᵥ ≤ p   ⇒   {n : z(n)∈Sₚ(n)} ∈ U.                 (1)

Indeed, on the V-large set where a_z(n)≤p(n), y_{a_z(n)} is incident with s_{p(n)}. Transport incidence with J, then apply Łoś on the U side. Crucially (1) holds for *all* p above the fixed threshold [a_z]ᵥ. The ultrafilter-large hit sets for different requests can be different; the proof never intersects infinitely many of them.

### 2. The matching relation factors through a linear order

Write x =∞ h if they agree on infinitely many coordinates in ω. Partition ω into successive finite intervals Iₙ of length g(n), and choose bijections eₙ:ω^{Iₙ}→ω. For x∈ω^ω put zₓ(n)=eₙ(x|Iₙ) and define Φ(x)=[a_{zₓ}]ᵥ∈P. Given p∈P, list Sₚ(n) in increasing order. If its j-th entry (counted from zero) is v, put the j-th digit of the decoded block eₙ⁻¹(v) into the j-th site of Iₙ in a real Hₚ. Fill unused sites with zero.

We have proved the Galois–Tukey implication

    Φ(x) ≤ p   ⇒   x =∞ Hₚ.                                  (2)

Indeed (1) gives a U-large, hence infinite, set of n with zₓ(n)∈Sₚ(n). On each such interval the enumeration index of zₓ(n) picks a site where Hₚ=x. Intervals are disjoint. This construction works for sets of arbitrary finite size g(n) and does not require the g(n) to be bounded or increasing.

Take an increasing cofinal sequence ⟨p_α:α<δ⟩ in P (every linear order without a last point has such a sequence at its cofinality). For every x, all H_{p_α} past some α(x) match x infinitely often. In particular:

1. At most δ reals suffice to match every x infinitely often (each x may use a different one).
2. Given any family X₀⊆ω^ω of size <δ, the set Φ[X₀] is not cofinal, hence has an upper bound p in the *linear* order P. The **one** real Hₚ matches every x∈X₀ infinitely often.

The distinction between these two quantifier orders is the whole point.

### 3. The two category cardinals

For the relation =∞ on Baire space the classical Bartoszyński–Miller identities are:

* d(=∞)=non(𝓜): the least size of a family whose members, between them, match every real infinitely often.
* b(=∞)=cov(𝓜): the least size of a family for which no one real matches every member infinitely often.

See [*On cardinal invariants related to Rosenthal families and large-scale topology*, subsection on eventually different and infinitely equal reals](https://www.sciencedirect.com/science/article/pii/S0168007225000569), which records both identities and cites the original results; also Bartoszyński–Judah, *Set Theory: On the Structure of the Real Line*, §2.4. These are equalities of cardinal numbers: one must not assume that every matching family is itself a nonmeager set.

To check the less familiar orientation explicitly, [Goto, Fact 3.3](https://arxiv.org/pdf/2109.04438v3#page=4) gives cov(𝓜) as the least size of a family for which no single slalom S with |S(n)|≤n hits every member infinitely often. A common matching real gives such a slalom through its singletons (ignore n=0). Conversely, for a family X of size <cov(𝓜), encode each of its members on successive blocks of length n (n≥1). Fact 3.3 supplies one width-n slalom for all the encoded reals. The decoding of §2 produces one real matching each original member infinitely often. This proves the asserted b(=∞) identity directly from the standard slalom theorem.

Consequently an isomorphism of our fixed pair implies

    non(𝓜) ≤ cf(ω^ω/V) ≤ cov(𝓜).

Under KT(ℵ₀) we take V=U given for this pair. Conversely, whenever cov(𝓜)<non(𝓜), these particular countable structures have nonisomorphic ultrapowers even when the two nonprincipal ultrafilters may be different. The result is necessary, not sufficient; it does not decide KT in the Sacks model. Together with [§4 of the existing paper](PaperProof.md) the same witnessing U also satisfies c^∃≤cf(ω^ω/U).

**Strictness of the improvement.** In the classical Laver model obtained by the length-ω₂ countable-support iteration over GCH, cov(𝓜)=ℵ₁ while 𝔟=𝔠=ℵ₂. For these values see [*Higher Dimensional Cardinal Characteristics for Sets of Functions II*, the Laver-model theorem and its proof](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/higher-dimensional-cardinal-characteristics-for-sets-of-functions-ii/608D96907A7FFF373965C3457F284EDA). Hence non(𝓜)=𝔡=ℵ₂ by 𝔟≤non(𝓜) and 𝔟≤𝔡≤𝔠. Both earlier necessary inequalities c^∃≤𝔡 and non(𝓜)≤𝔡 hold there (the first since c^∃≤𝔠), whereas the present result gives ¬KT(ℵ₀). Indeed, every nonprincipal V there has cf(ω^ω/V)=ℵ₂ between 𝔟 and 𝔡; our pair rules out even using different ultrafilters for the two factors. Thus the new upper bound cuts out a named model not excluded by either previous numerical test. We claim neither a new construction of the Laver model nor a classification of all models of KT.

### 4. Regular higher indices (an extension of the same argument)

For an infinite regular κ, let nm(κ)=d(=ᶜᶠ), cv(κ)=b(=ᶜᶠ), where =ᶜᶠ on κ^κ means equality on an unbounded set of coordinates. Use Goto's higher notation from [the author's slides](https://www.dmg.tuwien.ac.at/fb8/2025_slides/Goto.pdf): KT(κ;ℵ₀,κ) concerns countable languages, structures of size at most κ and a uniform ultrafilter over κ. It implies, for one witnessing U,

    nm(κ) ≤ cf(κ^κ/U) ≤ cv(κ).

Here is the only modification needed for the right-hand inequality at higher κ. Use the three-sorted A with X=κ, F=[κ]^{<ω} and K=ω as in [§7 of the existing paper](PaperProof.md). Build an increasing elementary chain ⟨B_α:α<κ⟩ of models of size ≤κ beginning with an elementary extension of A containing k* above all standard sizes. At stage α add in B_{α+1} one s_α of internal size ≤k* containing every point of B_α. Each finite subfamily of these type requirements is realized by the finite-set sentence used in §1, so compactness applied to the elementary diagram and Löwenheim–Skolem suffice. Take unions at limits; each stage and the union B have size ≤κ. If y first appears in B_α, it is incident with every s_β for β≥α (including when the s_β themselves are not nested). Thus for a sequence of points representing the inverse image of a request under an isomorphism, choose its function of stages in κ^κ. Every larger index function modulo V yields incidence, proving (1) with κ instead of ω. It is not necessary to assert that the higher s_α are nested.

The transported bound is still a function g:κ→ω with finite values increased to ≥1. Partition κ into successive finite blocks of sizes g(i): before every i<κ the ordinal sum of the previous sizes is <κ, and the full sum is κ. Since κ to a nonzero finite power is κ, each block can be coded by an element of κ. Uniformity makes every hit set unbounded; one recovered digit per hit block yields cofinal matching. Exactly (2) follows, with P=κ^κ/V and =ᶜᶠ on the left. The same cofinality and small-family arguments finish both inequalities, without assuming κ^{<κ}=κ. At strongly inaccessible κ, standard results identify nm(κ) and cv(κ) with non(𝓜_κ) and cov(𝓜_κ); see [Brendle–Brooke-Taylor–Friedman–Montoya, *Cichoń’s diagram for uncountable cardinals*, §3](https://eprints.whiterose.ac.uk/118463/1/cichon-large%28revised%29.pdf). We assert only the combinatorial version at general successors.

### Scope and provenance

Goto, Theorem 4.1, derived c^∃≤𝔡 from KT(ℵ₀). The earlier local manuscript obtained non(𝓜)≤cf(ω^ω/U)≤𝔡. This supplement replaces the upper bound 𝔡 by cov(𝓜) for the witnessing U, by exploiting directedness on the request side of (1). The classical category identities and finite-set test structures are credited above. Public searches by original identifier, title, invariant pair and question number in arXiv and indexed WRS and Hexagon results did not locate the same conclusion; the direct Hexagon query endpoint was unavailable here. This is not a priority certificate. This is an AI-assisted paper argument, without Lean or external peer review.