# A cardinal-preserving counterexample to Aguilera–Switzer Question 7.2

**Status:** Complete candidate relative-consistency counterexample in ZFC, independently checked internally, not externally peer-reviewed. No large-cardinal assumption, no Lean formalization. Importance suggested 4.4/5. The stronger lower-bound result below includes the original question once; it is not a separate question for counting purposes.

Juan P. Aguilera and Corey Bacal Switzer, *Reflection Properties of Ordinals in Generic Extensions*, [arXiv:2311.12533v1](https://arxiv.org/pdf/2311.12533v1#page=22), §7, Question 7.2, ask whether a strict increase of the least Σ¹₃-reflecting ordinal over its L-value necessitates ω₁ᴸ < ω₁. The answer is **no**, even for a ccc set-forcing extension of L. More strongly, the least Σ¹₃- and Π¹₃-reflecting ordinals can simultaneously be forced above any prescribed ordinal δ < ω₁ᴸ without changing ω₁ᴸ.

The original article's final journal metadata is *Annals of Pure and Applied Logic*, 177 (2026), 103765, doi:[10.1016/j.apal.2026.103765](https://doi.org/10.1016/j.apal.2026.103765). The numbered question and definitions were verified in both the [official open journal text, §7](https://www.sciencedirect.com/science/article/pii/S0168007226000485) and the public arXiv version; Q7.2 is unchanged.

## 1. The external forcing theorem

Use Vladimir Kanovei and Vassily Lyubetsky, *Models of Set Theory in which Nonconstructible Reals First Appear at a Given Projective Level*, Mathematics 8(6) (2020), 910, [doi:10.3390/math8060910](https://doi.org/10.3390/math8060910), Theorem 1 with their indexing integer n=2. In the special case used here, if b⊆ω in L is neither lightface Σ¹₂ nor lightface Π¹₂, there is a set-forcing extension of L in which b is lightface Δ¹₃.

The requirement that this extension preserve ω₁ is not an extra assumption. In the cited proof, §7.1, for the given b define c={2k:k∈b}∪{2k+1:k∉b}. The forcing K[U] obtained by restricting their almost-disjoint product to support in c is a regular subforcing of their basic forcing. Their Theorem 4 in §3 states that the basic forcing and every such regular subforcing satisfy the ccc. Lemma 9(ii) and the proof of Theorem 1 identify the requisite model as the generic extension by K[U]; Claim 3 of that proof gives Δ¹₃-definability of b. Thus this is a genuine cardinal- and cofinality-preserving set-forcing extension, in particular ω₁ is unchanged. We invoke the published theorem, not a new proof of it.

## 2. Making an arbitrary prescribed constructible wellorder lightface Δ¹₃

Work in L. Let δ<ω₁ᴸ be any infinite ordinal with δ≥max{(σ¹₃)ᴸ,(π¹₃)ᴸ}; the existence and countability of the two old ordinals is Proposition 2.1 of Aguilera–Switzer. Choose a strict wellorder W of ω of order type δ+1 and a real w coding W using a fixed recursive bijection ω²≅ω. Choose d⊆ω in L outside the lightface Σ¹₂ and Π¹₂ classes. Such a real exists in L by Cantor's theorem, since countably many parameter-free formulas each define at most one set of integers. Form b=w⊕d by even and odd positions. If b were lightface Σ¹₂ or Π¹₂ in L then its odd projection d would belong to the same class, contrary to choice of d.

Apply Kanovei–Lyubetsky Theorem 1 to b. In the resulting ccc extension M=L[G], every ordinal less than ω₁ᴸ remains countable, ω₁ᴹ=ω₁ᴸ, and b is lightface Δ¹₃. Recursive projection shows that membership in w, and its complement, is lightface Σ¹₃. W remains the same wellorder of ω, of order type δ+1, by absoluteness of the ground-model isomorphism.

## 3. A singleton test at the correct second-order complexity

All satisfaction calculations below take place in M and use **full** second-order semantics on L_α as in Aguilera–Switzer §1. In every L_α satisfying the first-order guard
```
G := “ω exists and Pairing holds”,
```
the natural numbers and all hereditarily finite sets are interpreted correctly. Arithmetic translates uniformly into the first-order part of the language, by finite-set coding of arithmetic operations. Quantification over reals means quantification over subsets of ω, represented by second-order predicates restricted to that set. Under full semantics these are *all* reals of M, not just those belonging to L_α.

Choose the two fixed lightface Σ¹₃ definitions A₁(k), A₀(k) that, in M's full second-order arithmetic, express k∈w and k∉w respectively. In prenex form write
```
A_i(k) ≡ ∃u ∀v ∃z θ_i(k,u,v,z)   (i=0,1),
```
with arithmetic θ_i and real variables u,v,z. The following single predicate on reals r has complexity Σ¹₃:
```
Code(r) ≡ ∃U ∀v ∃Z ∀k∈ω
             θ_{i(r,k)}(k,(U)_k,v,(Z)_k),
i(r,k)=1 iff k∈r.
```
Here U and Z are reals coding sequences of reals with fixed recursive coding. For correctness, if r=w then in M choose, for each k, a witness u_k for the appropriate A_i(k). By countable choice these form U. For any v choose the witnesses z_k and collect them into Z. Conversely if Code(r) holds, for each fixed k the slice u_k is a witness that the membership bit of r at k agrees with w. Thus r=w. This proof uses ZFC in the ambient extension, not an internal choice principle in L_α, and under full semantics Code picks the same unique real w in every guarded L_α.

We could instead use an equivalent projective normal form obtained by standard countable conjunction closure of the lightface pointclass; the displayed matrix makes the single outer existential block explicit.

## 4. Testing the order type of all ordinals of L_α

For any fixed natural number n, let W_r be the relation on ω coded by r and D_{r,n}={k∈ω:k W_r n}. On any L_α satisfying G, let I_n(r,F) be the first-order assertion (with second-order predicate symbols r and F) that F is the graph of a bijective order-isomorphism from the ordinals of the structure onto (D_{r,n},W_r). Explicitly every ordinal of the structure is paired with exactly one k∈D_{r,n}; every member of D_{r,n} is paired with exactly one ordinal; and the ordinal order given by membership agrees with W_r. Since L_α is transitive, its ordinals are precisely α. The Kuratowski pairs used to represent the graph belong to L_α by Pairing, even though F itself need not. Full second-order semantics therefore gives exactly
```
L_α ⊨ ∃F I_n(w,F)   iff   α = otp(D_{w,n},W).
```
Both directions are actual isomorphisms of external sets: any witness graph is an actual bijection, and conversely its graph is a subset of L_α.

Consider the following two sentences (a dummy ordinal parameter may be added if desired):
```
Ψ^Σ_n := G ∧ ∃r ∃F (Code(r) ∧ I_n(r,F)).
Ψ^Π_n := G ∧ ∀r (Code(r) → ∃F I_n(r,F)).
```
Real variables r are restricted to subsets of ω; in the universal assertion this is an antecedent. The first sentence is Σ¹₃, as one can merge its existential r,F with Code's leading block. Negating Code is Π¹₃, and an existential second-order isomorphism witness is Σ¹₁⊆Π¹₃, so the implication in the second sentence is Π¹₃; its outer universal r merges with that leading universal block. The first-order guard preserves both complexities. Because Code is nonempty and singles out w in every guarded structure, the universal sentence is not vacuous.

Consequently for both signs and every α,
```
L_α ⊨ Ψ^Γ_n   iff   G holds there and α = otp(D_{w,n},W).
```
If G fails the two sentences are false. No parameter for w, δ, or the forcing has been added to the language: the formulas A_i are actual parameter-free finite formulas furnished by lightface definability, and n is a fixed finite numeral.

## 5. Failure of reflection and answer

Each ordinal β≤δ is the order type of the W-initial segment below some natural n, since W has type δ+1. If β is a candidate reflecting ordinal in the range of interest, its L_β is pairing closed as noted in Aguilera–Switzer §1, and β>ω. To be explicit about the latter point, all β below the respective old least Γ¹₃-reflecting ordinal are already excluded by Lemma 2.2; the old reflecting ordinals are infinite and greater than ω (successor heights fail reflection using their last ordinal as parameter, and L_ω satisfies the first-order sentence asserting unboundedly many ordinals, which fails at all nonempty finite heights). Thus the guard G holds at any candidate β in this range.

Choose n as above. In M, L_β satisfies Ψ^Γ_n, but no L_α with α<β satisfies it, guarded or not. This contradicts Γ¹₃-reflection at β. This works for Γ=Σ and Γ=Π. The lower bound also uses Lemma 2.2, which says that an ordinal which fails Γ¹₃-reflection in L cannot become Γ¹₃-reflecting in an outer universe. Therefore in M simultaneously
```
σ¹₃ > δ,     π¹₃ > δ,     ω₁ = ω₁ᴸ.
```
For each fixed n≥3 the same excluded heights fail both corresponding level-n reflection properties, because the level-3 witness sentences belong to the corresponding higher levels. This gives a simultaneous lower bound at every fixed finite n≥3 in the same extension. There is no claim of a single model with least reflecting ordinal above every ordinal less than ω₁ᴸ. Taking δ=max{(σ¹₃)ᴸ,(π¹₃)ᴸ} gives a negative answer to the precise implication of Question 7.2. Because δ was arbitrary below the unchanged ω₁ᴸ above this lower bound, the result is stronger than just a single increase. The least reflecting ordinals continue to be countable in M by Aguilera–Switzer Proposition 2.1. There is no conflict with their preservation theorem for lightface Borel weakly homogeneous forcing: this forcing is the specific definability-changing almost-disjoint product/subforcing, not asserted to satisfy those hypotheses.

## Source and prior-solution check

The original arXiv v1 §7 p.22 and the official journal article §7 were checked; the independent auditor confirms exact Q7.2 wording and source lemmas.  the relevant Kanovei–Lyubetsky Theorems 1 and 4, Lemma 9(ii) as invoked in the proof, and §7.1 Claim 3 were checked in their full open publisher text. Search combinations on the original title and Question 7.2, reflective-ordinal forcing/ccc increases, and the two authors together with Kanovei–Lyubetsky yielded no direct pre-existing answer to the original question. Hexagon Math searches for “Aguilera Switzer reflecting ordinals”, “reflection properties ordinals 7.2”, “Kanovei Lyubetsky reflecting ordinals”, “ccc reflection ordinals” all returned no matching works. The same source record is already known from Question 7.1; the latest repository tree checked had the separate collapse-direction result but not the converse counterexample. This is bounded search evidence, not a claim of worldwide priority. The original forcing theorem is fully credited; the candidate contribution is its application to exact reflecting-ordinal heights. 
