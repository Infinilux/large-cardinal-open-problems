# The Galvin failure spectrum is closed at short-cofinality limits

**Independently reviewed candidate complete negative solution.** Shimon Garti, *Magidor-like forcing and the cofinality of the Galvin number*, [arXiv:2505.12804v1, Question 3.2](https://arxiv.org/html/2505.12804v1#S3), published Question 12, p. 1010 in *Comptes Rendus Mathématique* 363 (2025), 1003–1011 ([DOI 10.5802/crmath.760](https://doi.org/10.5802/crmath.760), [printed question page](https://arxiv.org/pdf/2505.12804#page=9)). Eran Alouf's question asks if it is consistent that a singular μ of cofinality ω₁ is the ordinary Galvin number gp, but every family of μ distinct clubs of ω₁ has a subfamily of size ω₁ with club intersection. The answer is **no, provably in ZFC**. This is independent of Questions 10(a),(b) about Magidor-like forcing over AD.

## General filter lemma

Let κ be an infinite regular cardinal, and let F be a proper filter on κ containing every end segment [i,κ), i<κ. A bad family is a set A⊆F such that for every B∈[A]^κ, ⋂B∉F, where the brackets now denote cardinality κ, not order type. Assume μ>κ is a limit cardinal of cofinality θ≤κ, and that for a cofinal collection of cardinals σ<μ there is a bad family of cardinality σ. Then there is a bad family of cardinality exactly μ.

**Proof.** Fix increasing cofinal cardinal sequence (σ_i:i<θ) in μ with κ≤σ_i<μ, and choose respective bad families A_i of size σ_i (using ZFC). We divide into two cases.

If θ<κ, put A=⋃_{i<θ} A_i. It has cardinality μ by the cofinal sizes and the fact that a union of at most μ sets of cardinalities at most μ has cardinality at most μ. For each κ-sized B⊆A, assign to every member its least index i with C∈A_i. Regularity of κ ensures some index has κ distinct members, since there are fewer than κ indices. The intersection of those members is not in F, so the smaller set ⋂B cannot be in the upward-closed filter F. This is the familiar case of a short union.

If θ=κ, for each i<κ form the truncated family

    A'_i={ C∩[i,κ) : C∈A_i } ⊆ F.

The intersection of a member of F with the end segment remains in F. For any fixed C'∈A'_i, fewer than κ members of A_i can map to C'. Indeed, if κ distinct C had that image, their intersection would contain C'∈F, contradicting the bad-family property. It follows that |A'_i|=σ_i: it is at most σ_i, and if it were less than σ_i, then its fibers of size less than κ could not cover a σ_i-sized set. For precision, when σ_i>κ, the bound |A_i|≤|A'_i|·κ immediately yields the contradiction; the borderline σ_i=κ follows from regularity of κ and the bound <κ on every individual fiber.

Each A'_i remains bad: for κ distinct truncated members choose one original representative in A_i per member. They are distinct since their images are distinct. The common intersection of the truncated family is a subset of the original common intersection, so it cannot belong to F.

Set A=⋃_{i<κ} A'_i. Again |A|=μ by the cofinal retained cardinalities. Let B∈[A]^κ. For C∈B choose the least i(C)<κ with C∈A'_{i(C)}. If the indices i(C) are unbounded in κ, then ⋂B⊆⋂_{C∈B}[i(C),κ)=∅, not in F. If the indices are bounded, their range has cardinality <κ; regularity gives a common index i(C)=i for κ distinct members of B. That subfamily of A'_i has intersection not in F, and again ⋂B∉F. This proves that A is bad. □

In the θ=κ case it is important to retain cardinalities after truncation; injectivity is neither claimed nor required. The argument also does not assume the A_i or A'_i are disjoint. The least-index rule handles cross-family duplicates.

## Application to the source question

Set κ=ω₁ and use the family of club subsets of κ. Technically the family of actual clubs is not upward closed, whereas its generated club filter F is. For a family of clubs the intersection of any subfamily is closed; hence it belongs to F exactly when it is unbounded, equivalently a club. The lemma's proof preserves actual clubs: the auxiliary operation C↦C∩[i,κ) yields another closed unbounded set. Thus starting with actual clubs, it concludes with a bad family of actual clubs.

Recall Garti's ordinary definition: gp is the least cardinal ν for which every family of ν⁺ clubs of ω₁ has an ω₁-sized subfamily with club intersection. Suppose gp=μ and μ>cf(μ)=ω₁. For every cardinal ν with ω₁≤ν<μ, by minimality, failure at ν⁺ is witnessed by a family of ν⁺ distinct clubs of ω₁ with every ω₁-sized subfamily having bounded intersection. Since μ is singular, cardinals ν⁺<μ of this form are cofinal in μ. The filter lemma yields a bad family of actual clubs of size μ. It follows in ZFC that

    (μ>cf(μ)=ω₁ and gp=μ)
        ⇒ ∃ A∈[Club(ω₁)]^μ ∀B∈[A]^ω₁, ⋂B is bounded in ω₁.

This is the negation of the requested additional property, making the proposed consistency scenario impossible. □

It does **not** refute the consistency of gp=μ with cf(μ)=ω₁. Garti's Claim 3.1 already produces a model at that cofinality with a bad family of size μ, in agreement with the theorem here. The theorem rules out the alternative non-attainment scenario asked in Question 3.2; it does not claim to establish a large-cardinal lower bound for the existence of such μ, nor does it resolve the distinct countable-cofinality consistency problem. The more general closure for tail-containing filters is an accompanying structural improvement.

## Provenance / bounded prior audit

- The exact arXiv v1 question and the published Question 12 were checked. The 2025 paper's §3 explains that the naive union of bad families of sizes cofinal in μ is safe for cf(μ)<ω₁ but can fail at cf(μ)=ω₁ because a large subfamily may use unboundedly many indices. The same paper gives the attaining model in Claim 3.1 and asks specifically whether non-attainment is consistent. The construction above repairs that obstacle by truncation with index-dependent tails rather than asserting that the naive union works.
- Garti–Hayut–Horowitz–Magidor, *Forcing axioms and the Galvin number*, Period. Math. Hungar. 84 (2022), 250–258, [author-posted text](https://www.researchgate.net/publication/353746990_Forcing_axioms_and_the_Galvin_number), Thm. 1.3(A),(B), Thm. 1.4, Cor. 1.5, Thm. 1.7, Thm. 1.9: the older PCF/cofinality argument assumes certain witnesses at the limiting cardinal and makes additional scale assumptions; it does not give this ZFC non-attainment exclusion with tail-truncating amalgamation. It is explicitly discussed and corrected in the 2025 paper. No restoration of the older claimed consistency-strength conclusion is asserted.
- Benhamou–Garti–Poveda, *Negating the Galvin property*, JLMS 108 (2023), 190–237: general filter Galvin properties and monotonicity, including Remark 4.1 about different Galvin targets, but the stated same-size full-Galvin failure at cf(μ)=κ is a different property from the ordinary κ-sized target studied here. No corresponding general short-cofinality closure proof was located.
- Exact searches for the original title/arXiv number, both question labels, Garti/Alouf + nonattainment/club tails/failure spectrum, checked indexed literature and public WRS/Hexagon/OpenMaths/aiXiv-style search results. No matching resolution was found. The user's repository main was checked via searches for arXiv ID 2505.12804, "Magidor-like forcing", and "Galvin number"; related distinct Galvin papers were present but this source/result was not found. These are bounded searches, not a proof of universal priority.

Importance 4.3/5: general structural closure of ordinary Galvin-failure spectrum for filters, resolving a stated 2025 question by an elementary uniform construction. No unproved claims remain in the proof; Independent mathematical audit passed on 29 December 2026; no Lean verification or external peer review is claimed.

Independent prior checks found no matching resolution of the non-attainment scenario; the prior AHJ results for Q2.4 are separate. The Garti/Henle/source-specific Hexagon audit returned zero for four queries; a separate repeat API check on the Galvin-tail-specific queries was rate-limited/forbidden, so no complete bibliographic audit is claimed. Both cases of the filter lemma, including cardinality preservation at the borderline σ_i=κ, were independently reviewed.
