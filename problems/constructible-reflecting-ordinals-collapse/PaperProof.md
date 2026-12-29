# Collapsing the constructible first uncountable ordinal already increases the least third-level reflecting ordinals

**Source and scope.** Juan P. Aguilera and Corey Bacal Switzer, [*Reflection Properties of Ordinals in Generic Extensions*, arXiv:2311.12533v1](https://arxiv.org/pdf/2311.12533v1#page=22), Question 7.1, asks whether ω₁ᴸ<ω₁ entails both (σ¹₃)ᴸ<σ¹₃ and (π¹₃)ᴸ<π¹₃. Their Corollary 6.4 establishes these conclusions assuming the stronger hypothesis ω₂ᴸ<ω₁. The following answers Question 7.1 affirmatively in ZFC. It assumes no generic-extension relationship with L and does not purport to settle Question 7.2 or Conjecture 7.3. The journal publication is *Annals of Pure and Applied Logic* 177 (2026), 103765, [DOI:10.1016/j.apal.2026.103765](https://doi.org/10.1016/j.apal.2026.103765). The [official 2026 journal text, §7](https://www.sciencedirect.com/science/article/pii/S0168007226000485) has the same question number and statement.

As in the source, second-order truth in L_β is full: sets quantified over at second order range over actual subsets of the domain, not only constructible subsets. We write σ=(σ¹₃)ᴸ and π=(π¹₃)ᴸ for the old least reflecting ordinals.

## Theorem

If η=ω₁ᴸ is countable in V, then neither σ is Σ¹₃-reflecting nor π is Π¹₃-reflecting in V. In particular,

    (σ¹₃)ᴸ < σ¹₃  and  (π¹₃)ᴸ < π¹₃.

The strict inequalities follow from the failures of reflection just stated and the lower bounds (σ¹₃)ᴸ≤σ¹₃ and (π¹₃)ᴸ≤π¹₃ of Aguilera–Switzer Lemma 2.2.

## 1. A low-complexity recognition predicate for the true constructible H_ω₁

We first work with ordinary reals in V. A real r codes a binary relation E on ω together with a satisfaction predicate S for the first-order structure (ω,E). Use any fixed recursive coding of these two relations by one real. We define a predicate C(r) by the following requirements:

(i) E is well-founded and extensional, and S satisfies the full first-order Tarskian recursion for (ω,E).

(ii) S witnesses that (ω,E) satisfies ZFC minus Power Set, formulated with Collection, together with V=L and the statement that every ordinal is countable.

(iii) Every constructible real occurs as the Mostowski collapse of an element of (ω,E).

We spell out both the complexity and semantic content of these requirements.

### Complexity

Well-foundedness of E on ω is Π¹₁, by the absence of an infinite descending sequence. Extensionality and correctness of the supplied satisfaction relation are arithmetical: quantify over formula codes and tuples of indices, verify the Boolean and first-order quantifier clauses, and check the axiom codes in the fixed recursive theory in (ii). Including S in the real code is important; no claim that the uniform unrestricted first-order satisfaction predicate is itself arithmetical in E alone is needed.

For a well-founded code satisfying (i)–(ii), occurrence of a particular real x in the collapse can be tested arithmetically in r and x: there is an index i, which S identifies as a subset of the model's ω, such that for every natural number k the bit x(k) agrees with membership of the model's numeral k in the set indexed by i. S identifies the numeral k by its recursively generated canonical first-order description. This same arithmetical test, written R(r,x), can be used for all real codes whether or not they are valid.

Constructibility of a real is lightface Σ¹₂, as also used in the source's Lemma 2.2. Thus requirement (iii) is written

    ∀x [ x∉L ∨ R(r,x) ].

Since x∉L is Π¹₂ and R is arithmetical, the displayed assertion is Π¹₂; explicitly if x∈L has form ∃u∀v A(x,u,v) with arithmetical A, this is equivalent to ∀x∀u∃v [¬A(x,u,v) ∨ R(r,x)]. Conjoining (i) and (ii) does not raise this complexity. Therefore C(r) is a parameter-free Π¹₂ predicate.

### Exact recognition

The set H_ω₁ as computed in L is exactly L_η, since condensation in L gives H_ω₁^L=L_(ω₁^L). In L, hereditary countability supplies closure under the ZFC-without-Power-Set axioms with Collection: a countable family of hereditarily countable witnesses can be collected into a hereditarily countable set, using choice in L. The relevant form of V=L holds internally, and every ordinal in this structure is countable by a bijection in the structure. Thus L_η satisfies the theory of (ii). It contains all the constructible reals. Under the theorem's hypothesis L_η is a countably infinite set in V (in L there is a bijection from η onto L_η); choose any real code for it and augment the code with its true first-order satisfaction predicate. Hence C has a witness in V.

Conversely, suppose C(r). The collapse of (ω,E) is a transitive model N of ZFC without Power Set, with Collection, and with V=L. The standard absoluteness of the constructible hierarchy for transitive such models gives N=L_δ, where δ=Ord∩N. More explicitly the model constructs the stages L_α for each α<δ; they are the true stages, by induction using absoluteness of satisfaction for the set structures at successor steps and union at limit steps. The assertion V=L inside N then implies N=⋃_{α<δ}L_α=L_δ.

If δ<η, L_δ cannot contain all constructible reals: inside L, L_δ is countable whereas the set of all constructible reals has cardinality η. This contradicts (iii). If δ>η, then the ordinal η belongs to N, which by (ii) contains an actual map witnessing that η is countable. But N⊆L, and such a map is impossible in L. Thus δ=η.

We have shown that the nonempty class of codes satisfying C consists exactly of the codes for L_η with their correct satisfaction predicates.

## 2. Computing the old ordinals inside the recognized structure

There are fixed first-order formulas D_Σ(a), D_Π(a) that pick out σ, π respectively in L_η. This observation is the same one used at the start of the source's Lemma 6.3. To explain why it holds: all countable constructible sets and in particular the L_ξ for ξ<η belong to H_ω₁^L=L_η. All constructible subsets of these countable structures (and finite tuples of such subsets and elements) are likewise in L_η. For each fixed projective level, the second-order satisfaction test for a formula with that finite number of alternating blocks of set quantifiers can therefore be written first-order in L_η: use ordinary first-order quantification over subsets of the given L_ξ for the second-order blocks and the definable first-order satisfaction relation for the set-sized structure, with its additional predicates. Natural-number formula codes, finite tuples of ordinal parameters, and the assertion that the truth of every formula of the required complexity reflects to some smaller level are consequently accessible in L_η. The fragment with fixed projective complexity admits a uniform first-order definition; no truth predicate for the universe is used.

This is precisely reflection in L, because the quantifiers over subsets in this computation range over all the subsets that exist in L, not merely those of an earlier constructible level. Taking the least ordinal with the reflection property defines D_Σ and D_Π. The old least reflecting ordinals are below η (the source's Proposition 2.1 applied in L). In any real code r satisfying C, the satisfaction relation in r therefore picks out unique element-indices i_Σ(r), i_Π(r) whose collapses are those exact ordinals. In particular the relation E restricted to the predecessors of i_Σ(r) has order type σ, and the analogous relation for i_Π(r) has order type π. The property that an ordinary natural number is one of these indices is arithmetical in r, because D_Σ, D_Π are fixed formulas and the code contains their satisfaction values.

## 3. Constructing the nonreflection witnesses of exactly the required complexity

For a transitive structure L_β, let the first-order guard J state that ω exists and the structure is closed under pairing. The old reflecting ordinals under consideration satisfy this harmless guard, as in the source's initial pairing-closure convention. One can use the usual necessary closure under pairing for reflecting levels; the first-order reflection properties alone rule out the small and unclosed levels. We include the guard so that no coding claim is needed in a level without ω or a graph-pairing operation.

In any L_β satisfying J, ordinary real variables may be represented by second-order variables required to be subsets of ω. Full second-order semantics makes this range exactly the reals of V, regardless of which reals are elements of L_β. First-order arithmetic in such variables is interpreted correctly on the actual ω. Therefore the Π¹₂ definition of C(r) from §1 can be used unchanged as a second-order formula in L_β, with all of its real quantifiers restricted to subsets of ω. In particular C still recognizes the true L_η, not a different level internal to the structure L_β.

Define a first-order-matrix condition I_Γ(r,f), for Γ=Σ or Π, as follows. The variable r is a second-order real code and f is a second-order relation represented by a set of ordered pairs from L_β. There is a natural number i such that the satisfaction predicate encoded in r says that i satisfies D_Γ. The graph f is an order-isomorphism from the ordinals of L_β with their membership order to the set of natural indices j with j E i, with the relation E on those indices. The ordinal predicate in L_β is the usual absolute bounded predicate for von Neumann ordinals. Pairing closure ensures that all needed pairs (ordinal,natural number) lie in the domain; quantification over f therefore covers all actual graphs of the indicated kind. The assertions that f has this domain and range, is bijective, and preserves and reflects order use only first-order quantification. Checking i with the r-coded satisfaction relation also uses only first-order quantification over ω. Thus I_Γ has no further second-order quantifiers.

For any β satisfying J and any r satisfying C, we have

    L_β ⊨ ∃f I_Σ(r,f)   ⇔   β=σ,
    L_β ⊨ ∃f I_Π(r,f)   ⇔   β=π.

Indeed full second-order semantics includes the genuine external graph when these two well-orders have equal order type, while the existence of any asserted isomorphism in this transitive structure gives a genuine order-isomorphism in V.

Now use the parameter-free second-order sentences

    ψ_Σ := J ∧ ∃r ∃f [ C(r) ∧ I_Σ(r,f) ],
    ψ_Π := J ∧ ∀r [ C(r) → ∃f I_Π(r,f) ],

where C includes the assertion that r is a subset of ω. In the Σ sentence, C is Π¹₂, so prenexing gives Σ¹₃: its initial existential block contains r and f. In the Π sentence, the negation of C is Σ¹₂ and the consequent is Σ¹₁. Their disjunction is therefore Σ¹₂, and prefixing the universal r-block gives Π¹₃. J is first-order and does not raise either complexity. All these complexity calculations take place in the same full second-order language over L_β; no real or ordinal parameter from outside L_β has been used. If a nonempty ordinal parameter tuple is required by convention, add a dummy parameter 0, which does not affect truth or complexity.

For the Π sentence, the universal implication is **not vacuous**: whenever J holds, the recognized-code set is nonempty by §1 and all of its real codes are available to full second-order quantification. All its members encode the same true L_η. Consequently for every β, the first sentence holds precisely at β=σ and the second holds precisely at β=π. At levels not satisfying J both are false, and at σ and π respectively J holds. At all remaining levels, the equivalences above establish the assertion.

Thus L_σ satisfies the Σ¹₃ sentence ψ_Σ but no smaller level does. This witnesses that σ is not Σ¹₃-reflecting in V. Likewise ψ_Π witnesses that π is not Π¹₃-reflecting in V. Combining with the source's Lemma 2.2 finishes the proof. ∎

## 4. Relation to the source and what is new

The argument uses the source's standard lower bound (Lemma 2.2), its countability/closure conventions, and its observation that the old reflecting ordinals can be computed inside L_η (Lemma 6.3). Rather than introduce an L-generic real for the collapse of the constructible continuum, we define a Π¹₂ predicate directly recognizing countable codes of L_η. Existence of a code follows from precisely η<ω₁, whereas existence of an L-generic for the collapse was the obstacle addressed by the stronger hypothesis in the original Corollary 6.4. Defining the recognized structure with the universal condition on constructible reals is the new ingredient.

The same argument for any fixed n≥3 yields (σ¹_n)ᴸ<σ¹_n and (π¹_n)ᴸ<π¹_n under η<ω₁, since for each fixed n one can replace the fixed D_Σ,D_Π formulas by their level-n versions, and the nonreflection witnesses have complexity Σ¹₃ and Π¹₃, which are contained in the corresponding higher levels. The comparison of mixed levels and the two other questions in §7 are not claimed resolved here.

This is a candidate paper proof, not a formal Lean development or peer-reviewed resolution. The arXiv v1 and official 2026 journal §7 both explicitly state Q7.1; the proof and literature dependencies were independently checked internally. Hexagon searches for source ID, reflecting ordinals, author combination, and exact title returned no match. Targeted literature and repository searches (latest main e1ba44a) revealed no same-question answer. No universal priority or external peer review is claimed.
