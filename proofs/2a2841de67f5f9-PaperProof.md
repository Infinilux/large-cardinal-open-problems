# The Cohen mantle is the ω₁-mantle

## Source and scope

Andreas Lietz, *The Axiom of Choice in the κ-Mantle*, [arXiv:2403.09015v1, printed p. 13, Question 3.23](https://arxiv.org/pdf/2403.09015v1#page=13), asks whether `N = M_C = M_ω₁` for his particular forcing construction. Here `N` is a tail intersection. We answer the second equality not merely in that construction but **in every model of ZFC**. No answer to the equality involving `N` is claimed.

The distinction of the definitions, given in Section 3.2 of the source, is essential. Throughout, the ambient universe is V. The ω₁-mantle is the intersection of all grounds W of V such that V=W[G] by some forcing P with W-cardinality below the fixed ambient ordinal ω₁^V. The Cohen mantle M_C is the intersection of all grounds W of V such that V is obtained from W by countable forcing *as computed in W*, equivalently by a Cohen real or trivial forcing. Thus the index classes of grounds can be different: an ω₁^V-small forcing in W can collapse an uncountable W-cardinal to countable, while countable forcing in W preserves its ω₁. The theorem is about the **intersections**, not equality of these two classes of grounds.

## Theorem

In ZFC, every ω₁-ground in the fixed-ambient-ordinal sense is either a Cohen ground (including the trivial ground V) or the intersection of two Cohen grounds. Consequently

    M_ω₁ = M_C.

**Proof.** Every Cohen ground is an ω₁-ground, so M_ω₁⊆M_C. To show the reverse inclusion, let W be any ω₁-ground of V. Fix an actual generic presentation V=W[G] by P∈W with W-cardinality below ω₁^V. If ω₁^W=ω₁^V, the forcing is countable in W, and we have the desired conclusion directly. (A countable forcing either yields a trivial extension on an atomic part or, below a suitable condition on an atomless part, is equivalent to ordinary Cohen forcing.)

Suppose instead that ω₁^W<ω₁^V. In the actual extension, the infinite W-cardinal μ=|P|^W is countable. The forcing of size μ preserves μ^+ of W by the μ^+-chain condition, and every smaller ordinal has W-cardinality at most μ, hence is countable in V. Therefore ω₁^V=(μ^+)^W. Restrict P below a condition in G forcing that μ is countable. By the standard uniqueness/absorption theorem for the Lévy collapse, this restricted forcing is forcing equivalent in W to Col(ω,μ). This is exactly the reduction used by Lietz in the proof of his Lemma 3.16 (the second case in his proof for the ω₁-mantle). One may also use Jech, *Set Theory*, Lemma 26.7, and the fact that the collapse absorbs every forcing of size at most μ. No additional large-cardinal or continuum hypothesis is involved.

Consequently write V=W[H], where H is W-generic for Col(ω,μ). Use the usual finite-condition collapse on finite partial maps from ω into μ. Splitting its countable domain into the even and odd positions is a forcing isomorphism, up to the two fixed bijections with ω:

    Col(ω,μ) ≅ Col(ω,μ) × Col(ω,μ).

Let H₀ and H₁ be the two resulting mutually generic filters over W. Set W₀=W[H₀] and W₁=W[H₁]. Both intermediate models separately collapse μ to have cardinality ω. In W₀ the **ground** collapse Col(ω,μ)^W is therefore a countable atomless poset; its countability follows from its ground size μ, and its atomlessness is absolute for this fixed set poset. The filter H₁ is generic for that fixed poset over W₀ by product genericity. Hence V=W₀[H₁] is a Cohen extension of W₀. Symmetrically V=W₁[H₀] is a Cohen extension of W₁. Thus both W₀ and W₁ are Cohen grounds under the source's definition, even though W itself need not be one.

By the ordinary mutual-generic-intersection theorem (Lietz records it as his Fact 3.21, attributed to Solovay), W₀∩W₁=W. Every member of M_C belongs to both these Cohen grounds, hence belongs to W. As W was an arbitrary ω₁-ground, this proves M_C⊆M_ω₁. ∎

## Further conclusion in Lietz's particular collapse construction

We can strengthen the agreement on subsets of κ given by the source's Proposition 3.22(ii) to an agreement on **all sets of ordinals**. This does not require the two choiceless models to agree on non-wellorderable sets.

Use precisely the model of Section 3.2: start in L with a Mahlo κ, force with the <κ-support product of Col(ω,α) for α<κ, and let V=L[G], so κ=ω₁^V. Denote the intersection of the tail models by N=⋂_{α<κ} L[G_{>α}]. The source proves in Corollary 3.20(ii) that every ω-sequence of ordinals in V belongs to some initial prefix L[G_{≤α}]. Each such prefix is obtained by forcing of size less than κ in L (κ is inaccessible in L). Hence every countable set b of ordinals in V has a covering set B in L of L-cardinality less than κ: enumerate b in V, take a prefix containing this enumeration, and use in L maximal antichains for the possible ordinal values at each natural-number argument of its name. The union of their sets of possible values has size less than κ in L and contains b. Finite and empty b are handled directly or by padding a countable enumeration.

Let A be a set of ordinals in N. For every B∈L consisting of ordinals and of L-cardinality less than κ, we have A∩B∈L. Indeed fix in L a bijection e:δ→B with δ<κ. The subset {ξ<δ:e(ξ)∈A} of δ belongs to every tail model, and therefore to N. By Proposition 3.22(ii), any such bounded subset of κ in N is in L. Decoding with e shows A∩B∈L, as desired.

Now let W be an arbitrary ambient-ω₁-ground of V. Write V=W[K] by a forcing of W-cardinality μ<κ. The trivial extension is immediate, so take μ infinite and set δ=(μ^+)^W≤κ. The standard small-forcing approximation theorem gives the δ-approximation property for W⊆V, where samples are sets a∈W with W-cardinality **strictly less than δ**, equivalently at most μ. (The source uses small-forcing approximation in the last inclusion of Proposition 3.22(ii); spelling out the threshold avoids dependence on the notational convention at Definition 3.8.) All ordinals are in W. For any such sample a to the set A, restrict a to ordinals (or to an ordinal containing A); the resulting set b has W-cardinality≤μ and is countable in V, since μ<κ=ω₁^V. It therefore has an L-cover B of L-cardinality less than κ as proved above. We have

    A∩a = A∩b = (A∩B)∩b ∈ W,

because A∩B∈L⊆W and b∈W. All the required δ-approximations have thus been verified, so the δ-approximation property implies A∈W. As W was arbitrary, every set of ordinals in N belongs to M_ω₁. The converse follows from the source's inclusion M_ω₁⊆N. Combined with our theorem above, we obtain

    N∩P(Ord) = M_C∩P(Ord) = M_ω₁∩P(Ord).

In fact these collections are exactly the sets A of ordinals in V such that A∩B∈L for every set B of ordinals in L of L-cardinality less than κ: sufficiency follows by the same κ-approximation argument, and necessity by the preceding proof. Accordingly Proposition 3.22(ii) is the special case of this assertion for subsets of κ.

## Consequences and limits

The global equality of local mantles settles one of the two equalities in Question 3.23. The source's observation that the definitions distinguish collapsing and noncollapsing grounds is correct, but this distinction does not produce different intersections. In particular its sentence at the start of Section 3.2 suggesting unequal mantles in general does not hold for the definitions as printed. The proof pinpoints why: two intermediate grounds that separately collapse the same μ convert the remaining collapse into Cohen forcing, while their intersection recovers the original ground.

In the particular bounded-support collapse model of Question 3.23 we now know

    M_ω₁ = M_C ⊆ N,

with equality on all sets of ordinals. Whether N equals this common mantle as a whole remains open in this manuscript: N is choiceless, so one cannot conclude full equality by coding every N-set with a set of ordinals in N. The result also does not answer the separate successor-cardinal Q3.35 or the weakly compact κ Q4.2. This is one complete equality subquestion, with a strengthening of the remaining comparison, not a claim that all of Q3.23 has been solved.

## Bounded source and novelty audit

The arXiv record lists v1 (14 March 2024) as the only version. The exact two definitions and collapse reduction are in Section 3.2 and Lemma 3.16, printed p. 11; Solovay's mutual-generic intersection is used by the source itself at Fact 3.21, printed p. 13. The collapse absorption theorem is also used in our repository's prior conditional Hamkins–Yao Q20 supplement; that earlier argument concerns HOD of collapse extensions and the local-mantle union, not the present two-Cohen-ground intersection/equality. Both prior techniques are expressly credited. Exact title, Q3.23, Cohen mantle/ω₁-mantle, and collapse-splitting/equality searches on 29 December 2026 did not find a matching subsequent proof. A fresh read of the repository main backlog and the earlier Hamkins Q20 supplement revealed no prior entry with this statement. No claim of worldwide priority is made.

Direct native Hexagon Math catalog searches for `Lietz`, `Cohen mantle`, `omega1 mantle`, and the exact source identifier `2403.09015` each yielded no matching works. The bounded search is not a substitute for peer review.

**Independent paper audit.** Separate readers checked the exact ambient versus ground countability definitions, the collapse reduction used by source Lemma 3.16, mutually generic split, and the additional bounded-prefix cover and approximation proof for all ordinal sets. Neither equality of the classes of grounds nor full equality with N is asserted. Importance 4.3/5. One explicitly requested equality, with scoped further progress on the remaining one; no external peer review or Lean verification.
