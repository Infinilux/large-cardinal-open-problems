# Cofinality and stationary-set preservation in supercompact Prikry intermediate models

**Problem.** Tom Benhamou and Gabriel Goldberg, *On Cohen Generic Sets in Supercompact Prikry Extensions*, [arXiv:2611.30821v1](https://arxiv.org/abs/2611.30821), dated 24 November 2026, Question 4.21 at the end of §4, PDF p.22. The question asks whether every projection of the κ⁺-supercompact Prikry forcing in which the old κ⁺ has cofinality at least κ preserves stationary subsets of S^{κ⁺}_{<κ}. The answer is **yes**. In fact, the assumption on cofinality can be weakened to uncountable cofinality, even for arbitrary intermediate ZFC models.

This strengthens the same paper's Theorem 4.1, where the old κ⁺ remains regular (and the intermediate extension is κ-distributive). The proof combines their iterated-ultrapower argument (Theorem 2.19, the Bukovský–Dehornoy analysis) with a simultaneous bounding argument extending their Claim 4.18. It does not assume the answer to Question 4.21.

## 1. Statement

Work in ZFC. Let κ be an uncountable cardinal, λ=κ⁺, and U be a normal fine κ-complete ultrafilter on Pκ(λ). Let P=Pr(U) be the usual normal fine supercompact Prikry forcing: a condition consists of a finite Magidor-order increasing stem t and a measure-one set A∈U of allowable later points, with the order by extending the stem through A and shrinking A. Here x≺y means x⊆y and |x|<|y∩κ|. This is forcing-equivalent to the tree presentation Pr_T(U), by source Corollary 2.16.

**Theorem.** Suppose G⊂P is V-generic and W is an intermediate ZFC model V⊆W⊆V[G] with the same ordinals. For every stationary S⊆{α<λ:cf^V(α)<κ} in V, if there is a club C⊆λ in W disjoint from S, then cf^W(λ)=ω. In particular, if cf^W(λ)>ω, W preserves all such stationary subsets of λ.

The club condition means closed in the ordinal topology and unbounded in λ; this definition applies whether or not λ is regular in W. Since λ is a limit ordinal and remains one, its cofinality cannot be finite. Every forcing projection in the source induces an intermediate generic ZFC model (equivalently, a complete Boolean subalgebra, allowing a restriction to a cone for a weak projection). Thus the theorem answers the question as stated.

## 2. Iteration and cut points

Let ⟨M_n,j_{m,n}:m≤n≤ω⟩ be the ordinary normal iteration of U as in source §2, where M_0=V. Write j_n=j_{0,n}, κ_n=j_n(κ), λ_n=j_n(λ), U_n=j_n(U), and j=j_{0,ω}. Put Λ=j(λ), K=j(κ), and define the following ordinals externally in V:

    ξ_n = sup j_{n,ω}[λ_n]      (n<ω).

The iteration uses the normal fine measure U_n on P_{κ_n}(λ_n). Set s_n=j_{n,n+1}[λ_n]∈M_{n+1}, η_n=sup s_n. Normality/fineness identify s_n with the usual one-step ultrapower seed. In M_{n+1}, |s_n|=λ_n<κ_{n+1}, cf(η_n)=λ_n, and η_n<λ_{n+1}. Indeed, M_{n+1} contains the seed and its increasing enumeration of length λ_n, and regards λ_{n+1} as a regular cardinal >κ_{n+1}>λ_n. The tail embedding j_{n+1,ω} has critical point κ_{n+1}>λ_n and preserves this enumeration pointwise in its index; in particular it is continuous at η_n. Consequently

    j_{n+1,ω}(η_n) = sup j_{n+1,ω}[s_n] = ξ_n.

Therefore ξ_n<ξ_{n+1}<Λ. Each element of the direct limit is in the range of a finite-stage map. Applying this to any ordinal below Λ shows sup_{n<ω}ξ_n=Λ.

For each finite n, the tail iteration j_{n,ω} starting with U_n is definable as a class over M_n. Its restrictions to sets are elements of M_n. The internal tail iteration agrees with the displayed external tail iteration: the same functions of the model and its measure define the successor ultrapowers; the finite-iteration equivalence relations and the ω-direct-limit equivalence relation are the same, and the well-founded transitive collapses are absolute. Thus, in particular, j_{n,ω}↾λ_n and ξ_n are objects of M_n. The range j_{n,ω}[λ_n] is a strictly increasing cofinal sequence in ξ_n of order type λ_n, which is regular in M_n. It follows that cf^{M_n}(ξ_n)=λ_n>ω.

## 3. Ground functions bound every interval between successive cut points

**Lemma.** For each n<ω and β<ξ_{n+1} there is a nondecreasing function g:λ→λ in V with

    j(g)(ξ_n) > β.

**Proof.** By the definition of ξ_{n+1}, choose γ<λ_{n+1} with β<j_{n+1,ω}(γ). The finite normal ultrapower M_{n+1} is generated over j_{n+1}[V] by the n+1 successive seeds

    a_i = j_{i+1,n+1}(s_i),  i≤n.

More explicitly, there is a V-function f:[Pκ(λ)]^{n+1}_≺→λ such that γ=j_{n+1}(f)(a_0,…,a_n). This is the usual finite iterated-ultrapower representation used in the source's Claim 4.18. To justify it, in one step every ultrapower element is [h]_{U}=j_1(h)(s_0). At a later step every element is j_{n,n+1}(h)(s_n) with h∈M_n; insert the finite representation of h from the induction hypothesis and apply j_{n,n+1}. Evaluation of a represented function on the new seed is itself evaluation of a ground function on the concatenated tuple (define a harmless default off the legitimate domains). Since the represented result γ lies in j_{n+1}(λ), replace the ground function's values outside λ by 0. The successive seed tuple is Magidor-order increasing by normality, so restriction of the representing function to the displayed domain preserves the value. In more detail, for i<n the lifted older seed a_i is in j_{n,n+1}[M_n]; it is the image of a subset of λ_n of M_n-size <κ_n. Thus a_i consists of images of elements of that small subset, is contained in s_n, and has size <κ_n=|s_n∩κ_{n+1}|. The induction preserves the earlier order relations.

The last seed is a_n=s_n; hence all a_i are subsets of η_n+1 of size <κ_{n+1}. Define, in V,

    g(α) = sup( { f(y)+1 : y∈[Pκ(α+1)]^{n+1}_≺ } ∪ {0} ),    α<λ.

This takes values below λ: |α+1|≤κ, κ is inaccessible (as it carries the normal fine measure), κ^{<κ}=κ, and λ=κ⁺ is regular. It is nondecreasing by domain inclusion. In M_{n+1}, elementarity and the preceding seed observation give

    j_{n+1}(g)(η_n) ≥ γ+1.

Apply j_{n+1,ω} and use j_{n+1,ω}(η_n)=ξ_n to obtain j(g)(ξ_n)>β. ∎

**Uniform version.** If ⟨β_n:n<ω⟩∈V and β_n<ξ_{n+1}, choose g_n as in the lemma (all functions lie in the fixed ground set {}^λ λ). By Choice and regularity of λ,

    g(α) = sup_{n<ω} g_n(α)

is a single nondecreasing ground function λ→λ. Then j(g)(ξ_n)≥j(g_n)(ξ_n)>β_n for every n. The sequence β_n need not belong to the direct-limit model or to the intermediate model used below; only existence of one ground g matters.

## 4. Transfer a hypothetical counterexample to the iterate

Suppose the conclusion fails, with S and C in W as in the theorem and cf^W(λ)>ω. The ordinary intermediate-model theorem gives a ground complete Boolean subalgebra B of RO(P) such that W=V[G∩B], identifying forcing conditions with their Boolean values. (For the original question it suffices directly to take the subalgebra associated with the projection.) Let Ċ be a B-name. There is a nonzero b∈B forcing that Ċ is closed unbounded in λ and disjoint from S, and that cf(λ)>ω. Choose a condition p∈P whose Boolean value is below b. Under j, j(b) in j(B) forces the corresponding assertions about j(Ċ), Λ and j(S), over M_ω.

Use the source Theorem 2.19 in the normal case: the sequence of lifted one-step seeds z_i=j_{i+1,ω}(s_i), i<ω, is a Prikry-generic sequence for j(P) over M_ω, and M_ω[z]=⋂_{n<ω}M_n. We can take a generic in this same extension containing j(p). For clarity, write p=(t,A) in the normal forcing presentation. Each z_i lies in j(A) by the measure-one seed property, and every entry of j(t) is ≺z_i by the smallness (<κ_i) of the corresponding j_i-images in M_i. The z_i themselves are ≺-increasing. Prefixing j(t) to a tail of z therefore produces a generic containing j(p), with the same extension. One can see genericity directly by restricting the original generic to a cone whose stem ends in a selected z_i, shrinking its measure-one part to j(A); replace that finite stem by the stem j(t) followed by z_i. Conditions in these two cones have precisely the same possible later points and measure-one refinements, so prefix replacement is an order isomorphism; the two generics determine one another. Call the resulting generic filter G*.

Let H=G*∩j(B), an M_ω-generic filter for j(B). We have j(b)∈H and

    M_ω[H]⊆M_ω[G*]=⋂_{n<ω}M_n ⊆ V.

The model M_ω[H] therefore contains a set C*=j(Ċ)^H which is closed unbounded in Λ, avoids j(S), and satisfies cf^{M_ω[H]}(Λ)>ω. In particular, C* belongs to every finite iterate M_n. Closedness, unboundedness in a fixed ordinal, and disjointness of these ordinal sets are absolute to the containing transitive models.

## 5. Each cut point is a gap of C*

Fix n<ω. We claim C*∩ξ_n is bounded in ξ_n. Otherwise, work in M_n, where C* and the set map j_{n,ω}↾λ_n exist. Since C* is closed in Λ, its restriction C*∩ξ_n would be a club in ξ_n. The range of j_{n,ω}↾λ_n is unbounded in ξ_n, and is closed under increasing sequences of length <κ_n whose supremum is below ξ_n. In fact, the corresponding inverse-image sequence is in M_n, has supremum δ<λ_n by regularity of λ_n, and j_{n,ω}(δ) is the supremum of the image sequence because the tail embedding has critical point κ_n and is continuous at ordinals of smaller cofinality in M_n. As cf^{M_n}(ξ_n)=λ_n>ω, alternating between the two unbounded sets for ω steps proves that their intersection is unbounded in ξ_n (the limit exists below ξ_n and belongs to both).

Thus the pullback

    D_n = { α<λ_n : j_{n,ω}(α)∈C* }

is an unbounded, <κ_n-closed subset of λ_n in M_n. By elementarity, j_n(S) is a stationary subset of {α<λ_n:cf^{M_n}(α)<κ_n} there. The ordinary club closure cl(D_n) of D_n in λ_n must meet j_n(S). An intersection point of cofinality <κ_n is already in D_n, by its <κ_n-closedness (or trivially if it is isolated in the closure). Choose such an α. Then j_{n,ω}(α) is in both C* and j(S), a contradiction. This proves the claim.

## 6. One function jumps over all gaps

In V put β_n=sup(C*∩ξ_{n+1}) for n<ω, with sup(∅)=0. By Section 5, β_n<ξ_{n+1}. The sequence exists in V because C* belongs to V and the ω-iteration and its cut points are definable from U. Apply the uniform version of the lemma to obtain g:λ→λ with j(g)(ξ_n)>β_n for every n.

Now work in M_ω[H]. The function j(g) is in M_ω, C* is in M_ω[H], and ξ_0 is an ordinal below Λ (hence in M_ω). Although the sequence of cut points need not be in M_ω[H], the following single recursion is available there by Replacement:

    a_0=ξ_0,
    a_{n+1}=min{α∈C*: α>j(g)(a_n)}.

Every step exists because C* is unbounded in Λ and j(g) maps Λ into Λ. By external induction, a_n≥ξ_n for each n: since j(g) is nondecreasing, j(g)(a_n)≥j(g)(ξ_n)>β_n, and there are no points of C* in (β_n,ξ_{n+1}); hence a_{n+1}≥ξ_{n+1}. As sup_n ξ_n=Λ, the set {a_n:n<ω} is cofinal in Λ. Cofinality is witnessed by this actual set of M_ω[H], contradicting cf^{M_ω[H]}(Λ)>ω. This concludes the theorem.

## Source and scope notes

- Exact source: [arXiv:2611.30821v1, p.22](https://arxiv.org/pdf/2611.30821v1#page=22), Q4.21. The source's Claim 4.18 (pp.21–22) supplies the finite-stage bounding idea, used here simultaneously for an arbitrary potential club; Theorem 2.19 (p.8) supplies the generic iteration. No regularity of the old λ in W, distributivity of W/V, fatness of the complement of S, or GCH is assumed.
- In the application to Q4.21, cf^W(λ)≥κ implies cf^W(λ)>ω, since κ is uncountable (and remains uncountable by the no-new-bounded-subsets property). The theorem's proof actually requires only the ordinal inequality cf^W(λ)>ω, so it remains valid independently of that observation.
- The theorem does not claim preservation of arbitrary stationary sets concentrated on cofinality ≥κ, nor does it address the case of countable cofinality.
- Bounded novelty screening: the exact arXiv listing currently has only v1, and searches for the paper title, Q4.21, supercompact Prikry stationary preservation in intermediate models, and source-author follow-ups surfaced the original paper and no matching solution. Direct Hexagon Works API searches for the arXiv identifier, Prikry stationary, supercompact Prikry, Cohen Generic Sets, and Benhamou Goldberg returned no works; the latest main branch contained no matching problem entry. These checks are bounded. Further independent prior and peer review remain necessary; this is a candidate proof of an exact listed open problem, not a claim of absolute priority.

**Additional scope (same proof).** The argument also works for a regular λ≥κ satisfying |Pκ(α+1)|<λ for every α<λ. Under this hypothesis every function g in Section 3 is bounded at each α by regularity of λ and the fact that a fixed finite Cartesian power of a set of cardinality <λ still has cardinality <λ. This is the only place where λ=κ⁺ was used. The normal fine measure on Pκ(λ), iteration, cut-point and stationary-set arguments, uniform countable supremum, and contradiction are otherwise unchanged. Thus in this wider setting as well, a club in an intermediate ZFC model avoiding a ground stationary subset of S^λ_{<κ} forces the old λ to have countable cofinality. No assertion is made here for arbitrary λ failing the stated local cardinality bound.
