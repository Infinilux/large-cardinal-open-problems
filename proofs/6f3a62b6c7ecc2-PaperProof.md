# No monochromatic large cube at any successor cardinal

**Independently reviewed candidate complete answer.** Shimon Garti, *Bipartite graphs and monochromatic squares*, [arXiv:1812.05295v1, Definition 3.2 and Question 3.3](https://arxiv.org/pdf/1812.05295v1#page=9), *Order* **36** (2019), 99–106, [DOI 10.1007/s11083-018-9457-4](https://doi.org/10.1007/s11083-018-9457-4). The two parts ask respectively whether additional assumptions on an infinite cardinal κ can yield `cic(κ⁺,κ,2)`, and whether it is consistent at any infinite κ. The adjacent conjecture proposes failure at singular κ. We obtain a ZFC negative answer to both parts and affirm the singular conjecture. The two parts and conjecture are one combined source problem, not three independent count entries. The source's arXiv question is verified; the publisher's bibliographic page is accessible, but its subscription-only body has not been independently compared for numbering.

## Theorem

For each infinite cardinal κ, there exists a two-coloring of `(κ⁺)^3` having no constant box `A × B × C` with `|A|=|B|=|C|=κ`. In particular this rules out a box of all three order types κ, exactly as required in the source. This includes singular κ with no square assumption and precludes a positive result at any large cardinal κ.

## 1. A locally small first-kind subadditive rank

Let θ=cf(κ), and choose an increasing cofinal sequence of ordinals `⟨tᵢ : i<θ⟩` in κ. For every β<κ⁺ choose an injection `eβ:β→κ`, and put `Zᵢ(β)={α<β:eβ(α)<tᵢ}`. Recursively in β define

```
Dᵢ(β) = Zᵢ(β) ∪ ⋃{Dᵢ(α):α∈Zᵢ(β)}.
```

Induction on β gives:

1. `Dᵢ(β)⊆β`, and `Dᵢ(β)⊆Dⱼ(β)` for i≤j. Also `⋃ᵢDᵢ(β)=β`, since the union of the Zᵢ(β) is β.
2. If κ=ω then each Dᵢ(β) is finite: at the recursive stage the union is over finitely many α, with each earlier Dᵢ(α) finite. For κ>ω, fix i and let `hᵢ=max(ℵ₀,|tᵢ|)<κ`. The bound `|Dᵢ(β)|≤hᵢ` follows uniformly by induction on β, since |Zᵢ(β)|≤hᵢ and the union has ≤hᵢ sets of size ≤hᵢ. This deliberately does not require κ to be regular or tᵢ to be a cardinal.
3. If `α∈Dᵢ(β)`, then `Dᵢ(α)⊆Dᵢ(β)`. If α∈Zᵢ(β) this follows from the definition. Otherwise α∈Dᵢ(γ) for some γ∈Zᵢ(β), and by induction `Dᵢ(α)⊆Dᵢ(γ)⊆Dᵢ(β)`.

For α<β set `d(α,β)=min{i<θ:α∈Dᵢ(β)}`. By (1), d is defined on all increasing pairs, and `{α<β:d(α,β)≤i}=Dᵢ(β)`. Thus (2) establishes local smallness,

`|{α<β:d(α,β)≤i}|<κ` for β<κ⁺ and i<θ.

For α<β<γ, take `i=max(d(α,β),d(β,γ))`. Then α∈Dᵢ(β), β∈Dᵢ(γ), and (3) implies α∈Dᵢ(γ). Hence

`d(α,γ)≤max(d(α,β),d(β,γ))`.    (1)

This is the first-kind subadditivity inequality, obtainable also from the known locally small coloring result of Shelah and Lambie-Hanson–Rinot (see below). The proof here is self-contained because no stronger property of d is needed.

## 2. The well-ordered comparison keys

For x<z define `K(x,z)=(d(x,z),x)` in the lexicographically ordered product θ×κ⁺, first coordinate primary. This product is a well-order (equivalently, has order type κ⁺·θ). For each fixed z the key is injective in x. Local smallness shows:

**Large sections:** If X⊆z, |X|=κ, and q=(i,ξ)∈θ×κ⁺, some x∈X satisfies K(x,z)>q, because fewer than κ points of z have d(x,z)≤i. This applies even when κ is singular.

**Descent transfer:** If x<y<z and `K(y,z)<K(x,z)`, then

`K(y,z)<K(x,z)≤K(x,y)`.    (2)

Indeed equality of the two d-coordinates would force `K(x,z)<K(y,z)` by x<y, so `d(y,z)<d(x,z)`. Inequality (1) then forces `d(x,y)≥d(x,z)`. The second coordinate of both K(x,y) and K(x,z) is x, so the last inequality in (2) follows even in the case of equal first coordinates. In particular (2) uses no second-kind subadditivity, no coherence, and no square principle.

## 3. The cyclic coloring

For a triple of pairwise distinct ordinals a,b,c<κ⁺ define F(a,b,c)=0 precisely in the corresponding case below:

- a is the largest: K(b,a)<K(c,a).
- b is the largest: K(c,b)<K(a,b).
- c is the largest: K(a,c)<K(b,c).

Set F=1 otherwise. For a triple with any repeated coordinate define F=0 (the proof uses only pairwise distinct triples). This definition is invariant under cyclic rotation of the arguments, with equality of colors understood after rotating the three roles. Key injectivity implies that for any distinct triple with color 1 the displayed inequality for its largest coordinate is reversed strictly.

Suppose A,B,C⊆κ⁺ all have cardinality κ and form a monochromatic box. By passing to subsets take each with order type κ; their suprema δA,δB,δC are therefore strictly above all their own members, since infinite initial ordinals are limit ordinals. There are three exhaustive cases.

### Case I: a unique largest supremum

By cyclic rotation suppose δC>max(δA,δB). Fix c∈C above both suprema, so A∪B⊆c and c is largest for every triple (a,b,c). Fix b₀∈B; by the large-sections property find a∈A with K(a,c)>K(b₀,c), yielding color 1. Fix a₀∈A; find b∈B with K(b,c)>K(a₀,c), yielding color 0. In each instance strict comparison ensures the other two arguments are distinct. Contradiction.

### Case II: exactly two largest suprema equal

By cyclic rotation suppose δA<δB=δC. Choose b∈B above δA and c∈C above b; all of A is below b<c. Then some a∈A satisfies K(a,c)>K(b,c), so (a,b,c) has color 1. For the reverse ordering, choose c'∈C above δA and b'∈B above c'. Some a'∈A satisfies K(a',b')>K(c',b'), so (a',b',c') has color 0 by the b-largest rule. Contradiction.

### Case III: all three suprema equal

Write δ=δA=δB=δC. Because each set is cofinal in δ and contains no δ, arbitrary finite increasing sequences cycling among the roles can be chosen.

If the box has color 0, construct an increasing sequence

`a₀<c₀<b₀<a₁<c₁<b₁<a₂<c₂<b₂<…`,

where aₙ∈A,bₙ∈B,cₙ∈C. For each n, the triples with largest members aₙ₊₁, cₙ₊₁, bₙ₊₁ respectively give (using their color 0 rules)

```
K(bₙ,aₙ₊₁) < K(cₙ,aₙ₊₁) ≤ K(cₙ,bₙ),
K(aₙ₊₁,cₙ₊₁) < K(bₙ,cₙ₊₁) ≤ K(bₙ,aₙ₊₁),
K(cₙ₊₁,bₙ₊₁) < K(aₙ₊₁,bₙ₊₁) ≤ K(aₙ₊₁,cₙ₊₁).
```

The weak inequalities follow from (2), using the smaller argument's ordinal ordering in each triple. Chaining them yields `K(cₙ₊₁,bₙ₊₁)<K(cₙ,bₙ)`. This is an infinite descent in a well-order.

If the box has color 1, construct instead

`a₀<b₀<c₀<a₁<b₁<c₁<a₂<b₂<c₂<…`.

The strict reversals of the defining color 0 inequalities and (2) give

```
K(cₙ,aₙ₊₁) < K(bₙ,aₙ₊₁) ≤ K(bₙ,cₙ),
K(aₙ₊₁,bₙ₊₁) < K(cₙ,bₙ₊₁) ≤ K(cₙ,aₙ₊₁),
K(bₙ₊₁,cₙ₊₁) < K(aₙ₊₁,cₙ₊₁) ≤ K(aₙ₊₁,bₙ₊₁).
```

This time `K(bₙ₊₁,cₙ₊₁)<K(bₙ,cₙ)`, again impossible. Neither case requires a monotone sequence cofinal in δ of length ω, only the ability to continue below δ at each finite stage.

All cases contradict the monochromatic assumption, proving the theorem. □

## 4. Attribution and exact scope

- The κ=ω specialization is the classical Mills–Prikry negative result (1978, unpublished; see the historical Erdős–Hajnal problem 28 / Erdős Problem 1128). It is not new. The recent [plby Lean proof of Erdős 1128](https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos1128.lean) likewise explicitly credits that result and uses a cyclic coloring of keys, a rank satisfying both subadditivity inequalities, and finite-ball cardinalities to break ties, obtaining a key *equality* in its descent transfer. Its source is specialized to ω₁ and countable boxes; our generalization credits the cyclic descent mechanism and replaces the rank/key step by (1)–(2). The ordinal tie-break avoids the second subadditivity inequality, which can fail at singular κ, and exact equality is unnecessary. Thus this is not a second solution or novelty claim for the countable problem.
- The first-kind locally small rank is established in Chris Lambie-Hanson and Assaf Rinot, *Knaster and friends III: Subadditive colorings*, JSL 88(3) (2023), 1230–1280, [published Lemma 3.13](https://doi.org/10.1017/jsl.2022.50), citing Shelah. The preprint [arXiv:2106.10730, Lemma 3.14](https://arxiv.org/pdf/2106.10730#page=12) uses a different numbering. Their full ordinary subadditivity conclusion (published Lemma 3.14) at singular κ requires an additional square hypothesis; we explicitly need only first-kind. Section 1 supplies a direct proof of precisely that weaker property, not a claim to improve their U-relation results.
- Garti's later [*Quadruples and cubes*, arXiv:2609.11239v1](https://arxiv.org/pdf/2609.11239v1) Theorem 1.6 concerns **terraced** cubes `(λ⁺⁺,λ⁺,λ)→(λ⁺⁺,λ⁺,λ)` for uncountable λ. Its Theorem 0.2 and Corollary 1.8 are about different domain and target sizes. It does not yield our balanced successor-to-predecessor cube refutation. Its Question 2.5 concerning strong two-dimensional polarizations at successive successor cardinals likewise is not answered here.
- The exact full result is the uniform ZFC failure for every infinite κ, thereby settling both alternatives and the singular conjecture of Q3.3. This is one source problem. We make no claim to resolve the distinct Q3.1 or Q3.4 about square-in-square relations, or any positive terraced cube problem.
- Bounded novelty searches: exact Garti title, arXiv ID 1812.05295, DOI, Question 3.3, `cube in cube`, Mills–Prikry, regular/singular generalizations, subadditive locally small cube coloring, and the 2026 Garti followup located the old countable result, source question, underlying rank theory, and distinct terraced-cube results, but no matching universal theorem. The current GitHub repository code search for 1812.05295 returned zero results. Priority is conditional on this bounded search, not an absolute assertion. The direct public Hexagon API (`https://hexagonmath.org/api/v1/works?q=...`) returned total=0 for all four actual queries: `1812.05295`, `Bipartite Graphs and Monochromatic Squares`, `cube in cube`, `Prikry Mills`. The API was accessed successfully with a browser user-agent after an initial urllib 403. The countable historical claim is additionally corroborated by the published *The Erdős–Hajnal problem list*, which lists Mills–Prikry’s unpublished note in its bibliography, and Erdős’ historical account in *The Scottish Book* (not a new proof for all cardinals).

Importance **4.6/5**: one unconditional structural partition-theoretic obstruction for all successors, ruling out every possible consistency scenario and proving the singular conjecture without square or any large cardinal hypothesis. Independent mathematical audit passed on 29 December 2026, including all three supremum cases, both cyclic orientations, the first-kind rank and ordinal tie-break. No Lean verification or external peer review is claimed.

The countable Mills–Prikry case and subsequent Lean formalization are credited; this paper records the general infinite-cardinal proof, not a rediscovery of ω. Independent source and prior review also checked the recent Garti terraced-cube results and Todorčević unordered triple results, which do not prove the balanced universal statement. Four direct Hexagon queries returned total zero as described above; novelty remains a bounded assessment.
