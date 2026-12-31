# A nontrivial failure of choice with supercompactness from a proper class of extendibles

**Status (2026-12-31):** Candidate paper deduction answering the broad relative-consistency question of Hayut–Karagila, restated as Duncan–Goldberg–Karagila Question 5.2. The relative-consistency conclusion uses the new, not yet independently established in this repository, canonical-model theorem of Gabriel Goldberg (28 December 2026 version). We prove the small-forcing obstruction in detail independently of that construction. This is not an assertion that a single supercompact suffices, not a formalization of the canonical-model theorem, and not a separate claim about the HOD conjecture.

## 1. Exact question and inputs

Duncan, Goldberg and Karagila, *Large cardinals, small violations of choice*, [arXiv:2611.05140v1](https://arxiv.org/pdf/2611.05140v1), p. 16, Question 5.2, ask whether a nontrivial failure of choice in the presence of a supercompact is consistent relative to large cardinals compatible with ZFC. They particularly hope for an upper bound of a single supercompact, but that is stronger than the broad question. Their original question is credited to Hayut and Karagila, *Critical cardinals*, Israel Journal of Mathematics 236 (2020), 449–472, [arXiv:1805.02533](https://arxiv.org/abs/1805.02533).

Their test for triviality at a supercompact κ is whether the set forcing which finitely supports collapses of V_α, α<κ, restores AC. Thus failure of the global principle SVC is sufficient for nontriviality at every supercompact. Recall that SVC asserts that a single set S suffices, together with varying ordinal factors, to surject onto every set. We use Blass's characterization (the cited paper's Fact 2.2): ZF's universe satisfies SVC iff some set forcing restores AC. In particular, ¬SVC is stronger than merely the failure of their specific forcing to restore choice.

The new input is the Berkeley Inner Model Theory Group, *A canonical model of set theory* (the title page states that its current form was written by Gabriel Goldberg), [author's manuscript](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf), dated **28 December 2026**. The retrieved PDF on 31 December 2026 has 380,331 bytes and SHA-256 `17fd4321ed9e91a99fad8a692cd6fb0c8f9fd7fa44a46cde23b69def5b3a2a57`, so the version and theorem numbering can be independently identified. We use only the following conclusions of that manuscript under an ambient proper class of extendible cardinals:

* N is an inner model of ZF with all ordinals. Proposition 2.4 (printed p. 3) gives ambient ω-sequence closure, and Theorem 2.8 (p. 4, explicitly for every X∈N) gives the club measure in N on ambient countable subsets of X.
* Theorem 3.7 (p. 17), asserting that any ambient extendible δ makes N a weak extender model with δ-cover and δ-approximation, together with Theorem 3.9 (p. 18, credited to Hamkins), asserting that an inner model with such properties at inaccessible δ inherits ambient extendibles above δ, imply a proper class of extendible cardinals in N: above a fixed lower bound, ambient extendibles remain extendible in N. This is also explicit at the start of the proof of Theorem 3.11. We do not use the vaguely quantified universality assertion of Theorem 3.10 for a specific large-cardinal definition.
* Proposition 3.12 (p. 18) makes every ambient regular uncountable cardinal measurable in N by the ω-club filter, i.e. the pushforward of the club measure under supremum, as a measure in N.
* Proposition 3.13 (p. 18) says that for any ambient singular limit λ of extendibles, λ is singular in N and the successor λ⁺ is computed correctly by N.

The original canonical-model paper's AI statement (p. 19) gives its development and audit credits. We explicitly rely on these theorems as literature inputs, not on the manuscript's HOD-refutation conclusion. If the canonical-model theorem requires correction, the relative-consistency conclusion below depends on precisely the displayed inputs surviving.

**Main conclusion, relative to those inputs.** Consistency of ZFC + a proper class of extendibles implies consistency of ZF + a proper class of supercompact cardinals (in the embedding sense of Definition 3.1 of Duncan–Goldberg–Karagila) + ¬SVC. In particular, the broad relative-consistency question in Q5.2 has an affirmative solution from a ZFC large-cardinal hypothesis, if the cited canonical-model inputs are valid. The very same model is a countermodel to Woodin's **Axiom of Choice Conjecture (ZF)**; see §4.1 for the exact source statement and the distinction from the manuscript's own HOD result.

For completeness, the following purely ZF obstruction explains why the measurable successors provided by that construction rule out SVC even when the choice-restoring forcing is non-wellorderable.

## 2. A choiceless small-forcing measure lemma

Work in a model M of ZF, let κ be an infinite cardinal, and let U∈M be a nonprincipal κ-complete ultrafilter on κ. Here κ-completeness means closure under intersections of sequences indexed by ordinals less than κ, in M. Write h(X) for the Hartogs number of X. Let P∈M be a nonempty set forcing, and suppose internally that

    h(Powerset(P)) ≤ κ.                                               (1)

**Lemma 1 (pattern intersection).** For every P-indexed family (A_p : p∈P) in M of members of U, its intersection belongs to U.

*Proof.* For each ξ<κ define its membership pattern

    e(ξ) = {p∈P : ξ∈A_p}.

The image of e is a subset of Powerset(P) and is wellorderable by the least ordinal at which each pattern occurs. By (1) its cardinality as a wellorderable set is some η<κ. The fibers therefore form an η-indexed partition of κ, which can be enumerated in M. At least one fiber is U-large, by κ-completeness and the ultrafilter law. If its pattern misses any p, that fiber is disjoint from A_p∈U, impossible. The pattern is P, so its fiber is exactly the desired intersection. This argument does not assert that P itself has any well-order. ∎

The same conclusion applies to families indexed by any set obtained by restricting P, or finitely many copies of P: use the lemma on each copy with κ substituted as the value at unused coordinates, and then intersect finitely many results.

**Lemma 2 (measure extension).** If G⊂P is M-generic and (1) holds in M, then in W=M[G] there is a nonprincipal ultrafilter U* on the ordinal κ extending U, closed under all W-sequences of its members of length less than κ. In fact, it is the upward closure of U in Powerset(κ)^W.

*Proof.* Define the actual set in W

    U* = {X ⊆ κ : ∃A∈U (A⊆X)}.

This uses the old U as a set parameter and no predicate for the ground model M. Proper filterhood and uniformity (every member is unbounded in κ) follow from U, as bounded sets are U-small by nonprincipality and κ-completeness. It remains to prove the ultrafilter law and completeness in the extension.

Every subset X of κ in W is the interpretation of a P-name of the form

    τ_A = { (check ξ,p) : (ξ,p)∈A },

where A∈M is a subset of κ×P. Indeed, take all pairs (ξ,p) for which p forces membership of check ξ in any given name for X; the forcing truth lemma then gives X exactly at G. This uses no maximal antichain selection. All these names can be collected into one set in M.

Fix such a name τ. For q∈P let

    B_q^+ = {ξ<κ : q ⊩ check ξ∈τ},
    B_q^- = {ξ<κ : q ⊩ check ξ∉τ}.

These are two P-indexed families in M by the forcing theorem for set forcing in ZF and Replacement. Below any p₀∈P the two families of decision sets cover κ, since every membership statement can be decided densely. If none of these decision sets for q≤p₀ were in U, all their complements would belong to U. Lemma 1, applied to each of the two families (put κ at unused indices), would give a U-large empty intersection, a contradiction. Thus the set of q with either decision set in U is dense in P and belongs to M. G meets this dense set, proving that X or κ\X lies in U*. Consequently U* is an ultrafilter.

Now suppose a sequence f=(X_i:i<η) belongs to W, η<κ, and every X_i∈U*. Fix a ground name dot f and a p₀∈G forcing that dot f is a function with domain check η into Powerset(check κ). For each i<η and q≤p₀ form in M

    B(i,q) = {ξ<κ : q ⊩ check ξ∈dot f(check i)}.

Define C(i,q)=B(i,q) if q≤p₀ and B(i,q)∈U, and C(i,q)=κ otherwise. Lemma 1 gives C_i=intersection_{q∈P} C(i,q)∈U. This family of C_i is in M, so C=intersection_{i<η} C_i∈U by κ-completeness in M.

Fix any i<η. Since X_i∈U*, there exists A∈U with A⊆X_i. The forcing truth lemma gives q∈G, q≤p₀, forcing check A⊆dot f(check i). Hence B(i,q)⊇A belongs to U. The definition of C gives C⊆B(i,q)⊆X_i. No simultaneous selection of A or q for all i is needed. The single ground member C therefore lies in the intersection of all X_i, which proves the required completeness. ∎

The proof is an ordinal-sequence-completeness variant of the small-forcing preservation phenomenon; it avoids a choiceless ultrapower/Łoś assumption and does not presume a wellorder of P or of its antichains. We make no claim that the general preservation lemma itself has no antecedents.

**Corollary 3 (measurable successors obstruct SVC).** ZF proves that if there are unboundedly many successor initial ordinals \(\kappa=\lambda^+\) carrying nonprincipal κ-complete ultrafilters on κ, then ¬SVC.

*Proof.* Otherwise by Blass choose set forcing P restoring AC (one may also allow a condition which forces AC). Choose such an old measurable successor κ sufficiently large that (1) holds. This is possible because h(Powerset(P)) is an ordinal in the ground model. In a P-generic extension with AC, Lemma 2 produces a nonprincipal ultrafilter U* on κ, still closed under intersections of <κ-many sets.

First κ is still a cardinal: a surjection from η<κ onto κ would exhibit an η-indexed family of complements of singletons in U* with empty intersection. It is also regular: otherwise a cofinal sequence of length <κ gives an empty intersection of complements of bounded initial segments. Thus U* is a genuine witnessing measurable ultrafilter in the ZFC extension. But κ is the successor cardinal of the extension's cardinality of λ. Indeed, every old ordinal α with λ≤α<κ can be injected into λ in M, and these injections persist. All ordinals below λ have cardinality at most that of λ in W, and κ remains a cardinal strictly above that cardinality. So there is no W cardinal strictly between |λ|^W and κ. This contradicts the ZFC fact that every measurable cardinal is inaccessible, hence is not a successor cardinal. ∎

This corollary is purely in ZF, irrespective of an ambient choice model. It concerns actual measures in the choiceless model, not the weaker property of bearing a normal measure in an outside universe.

## 3. Application to the canonical model

Assume ambient V satisfies ZFC and has a proper class of extendible cardinals. Let N be the canonical model from the specified manuscript. For any ordinal bound, take a singular limit λ of ambient extendibles above the bound (e.g. the supremum of a strictly increasing ω-sequence of such cardinals). Proposition 3.13 gives

    κ = (λ⁺)^N = λ⁺ in V,

so κ is an ambient regular uncountable cardinal. Proposition 3.12 gives an actual nonprincipal κ-complete measure on κ in N. Thus N satisfies the hypothesis of Corollary 3 and N⊨¬SVC.

We spell out an independent ambient proof of this last step, to clarify the interface with Proposition 3.12 even without relying on Lemma 2.

Suppose toward contradiction SVC in N; fix a choice-restoring set poset P∈N and a condition p forcing AC. Pick λ as above and also larger than |P|^V, and let κ=λ⁺. Choose ambient-V generic G through p, which is also N-generic. Put W=N[G]⊆V[G], with W⊨ZFC. The same P, with the same order, is a set of ambient size less than κ. In V[G] both λ and κ remain cardinals, and κ remains regular. Hence they remain cardinals in W, and the ground N bijections for all α∈[λ,κ) show that κ=λ⁺ in W.

Let U be the ω-club measure in N supplied by Proposition 3.12, the pushforward by supremum of the club measure from Theorem 2.8 on ambient countable subsets of κ. By ambient ω-sequence closure of N, these countable subsets are the same in N. We claim:

    For every B∈U, some ambient ground club C⊆κ satisfies
    C∩(S^κ_ω)^V ⊆ B.                                                (2)

Here S^κ_ω is the set of ordinals less than κ of cofinality ω, and all ambient-ground references in (2) refer to the original V. The pushforward definition gives an ambient club K in the set of countable subsets of κ such that sup(a)∈B for a∈K. In ambient V, select recursively for each finite s⊆κ a∈K denoted a_s containing s and all a_t for proper subsets t⊊s; this is possible by unboundedness and countability. The set of limit ordinals β<κ for which every finite s⊆β satisfies a_s⊆β contains a club C (take closure points of a function bounding these countably-valued outputs, using regularity of κ). If β∈C has ambient cofinality ω, take finite sets s_n from a cofinal ω-sequence in β increasing with n. The union of the increasing chain a_{s_n} belongs to K by its club closure under countable increasing unions, is contained in β, and has supremum β. Thus β∈B, proving (2).

In particular, any V-family of <κ old members of U has nonempty intersection, even if that family itself is not in N: intersect the ambient clubs in (2), preserving clubness, and choose a ground cofinality-ω point. Here (2) is an external property of the measure; it does not assert that every ambient club is in N.

In W form U* as the upward closure of old U, a set by Separation. Given a ground N-name τ for a subset X⊆κ in W (use the bounded canonical names of Lemma 2 if desired), for each p₀∈P both signs of all the N-forcing decision sets below p₀ cover κ. If none were U-large, their complements would form an ambient V family of <κ members of U with empty intersection. So some condition below p₀ decides a U-large set of ordinals with a single sign. This dense set belongs to N by the forcing theorem and Replacement. Therefore U* decides all W subsets of κ.

To verify completeness in W, let (X_i:i<η) belong to W with η<κ and X_i∈U*. In ambient V[G], use AC to choose for each i a ground V club C_i on κ with C_i∩(S^κ_ω)^V⊆X_i, by (2). Every C_i belongs to the fixed ground set of clubs. The ambient poset P is κ-cc by its V cardinality. Thus the range of this η-sequence of ground sets is covered by one ambient V set of <κ ground clubs: take a V-name for the sequence and a condition forcing that its values lie in the given ground set, use maximal antichains deciding each value, and collect all possible values. There are fewer than κ in total. Intersect all those clubs in V and choose a point in (S^κ_ω)^V. This point is in every X_i. So each W-sequence of U* members of length <κ has nonempty intersection. If the intersection itself were not in U*, its complement would be in U*, and adding that one complement would contradict the nonempty-intersection property. Thus U* is κ-complete in W. It is nonprincipal by (2), and W is a ZFC model where κ is a successor. Contradiction.

Both proofs use the same original N. Neither requires genericity or an ultrapower in a new choiceless model to satisfy a version of Łoś's theorem.

## 4. Supercompactness in the exact embedding sense

A possible definitional pitfall is that a normal fine measure and an elementary embedding need not present the same notion in ZF without additional hypotheses. Thus we do not use Corollary 2.9's ω₁-supercompactness statement to infer Definition 3.1 of the question paper.

Fix any sufficiently high ambient extendible κ. Theorem 3.7 together with Theorem 3.9 makes κ extendible internally in N, in the usual rank-embedding sense. Given γ₀≥κ, choose an ambient inaccessible limit ordinal γ>γ₀ in N's ordinals. Ambient inaccessibility implies the following property, interpreted internally in N:

    (*) γ is a limit ordinal, and for every ν<γ there is no
        cofinal function from V_ν^N into γ in N.

Indeed the domain V_ν^N is a subset of ambient V_ν, of ambient cardinality <γ. All the relevant functions, and the objects V_ν^N, belong to V_(γ+1)^N if they exist; finite rank overhead for ordered pairs is harmless at a limit rank. Hence (*) holds in V_(γ+1)^N as well.

By the internal extendibility of κ take a rank embedding in N,

    j: V_(γ+1)^N → V_(γ'+1)^N

with critical point κ and j(κ)>γ. Here γ'=j(γ), since γ is the largest ordinal of the domain and γ' is the largest ordinal of the target. (One can start with the standard extendibility definition allowing arbitrary target rank; the presence of a largest ordinal forces that target rank to be a successor.) Elementarity transfers (*) to γ'. The assertion about nonexistence of cofinal maps is absolute upwards to N for each ν<γ', since the graph of any such map has rank at most γ' and is therefore already in V_(γ'+1)^N.

The restriction \(j_0=j\upharpoonright V_\gamma^N\) is a set in N, elementary from \(V_\gamma^N\) to the transitive set \(R=V_{\gamma'}^N\), with critical point κ and \(j_0(\kappa)>\gamma_0\). For any N-function \(f:V_{\gamma_0}^N\to R\), compose with the internal rank function. This is a map from \(V_{\gamma_0}^N\) into γ'. By (*) its ordinal-valued image is bounded below γ'. Since γ' is a limit ordinal, the rank of the whole graph of f is less than γ'. Thus f∈R. This proves \(R^{V_{\gamma_0}^N}\subseteq R\) internally in N, which is precisely the closure demanded by Definition 3.1. We have shown actual local supercompact embeddings for every γ₀, for every sufficiently high κ among the ambient extendibles. They are therefore a proper class of supercompacts in N in the question paper's stronger definition.

Together with ¬SVC this yields the Main conclusion, and indeed nontrivial failure of choice at every such κ.

### 4.1. Corollary: the Axiom of Choice Conjecture

In Woodin, *In search of Ultimate-L: the 19th Midrasha Mathematicae Lectures*, Bull. Symbolic Logic 23 (2017), 1–109, [Definition 3.51, printed p. 29](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BDBD4F26AC73B54AA7CD76CD5808B957/S1079898616000342a.pdf/div-class-title-in-search-of-ultimate-span-class-italic-l-span-the-19th-midrasha-mathematicae-lectures-div.pdf#page=29), the Axiom of Choice Conjecture is precisely the assertion in ZF that for any extendible cardinal δ, forcing with Coll(ω,V_δ) restores AC in the whole generic extension of the universe. It is not an assertion about AC merely inside the rank V_δ. Duncan–Goldberg–Karagila restate it in §3 as SVC with seed V_δ (the corresponding finite-sequence formulation of Fact 2.2 is equivalent here since the relevant extendible ranks are closed under finite tuples).

The canonical model N just analyzed has a proper class of extendible cardinals and fails SVC. In particular, for any of its extendibles δ, the set forcing Coll(ω,V_δ^N), computed in N, cannot have an extension satisfying AC, by Corollary 3 (or the ambient argument in §3). This is a countermodel to the exact assertion of Definition 3.51 from a ZFC-compatible large-cardinal hypothesis:

    Con(ZFC + a proper class of extendibles)
      implies Con(ZF + a proper class of extendibles + ¬Woodin's AC Conjecture),

relative to the stated canonical-model inputs.

Thus the same implication both answers Hayut–Karagila/Duncan–Goldberg–Karagila Q5.2 and supplies a conditional negative resolution of a named Woodin conjecture. The latter is distinct from the HOD conjecture, whose refutation is already Theorem 3.11 of Goldberg's source. The new implication is the no-SVC conclusion; the underlying N construction belongs entirely to the source author. No separate independent contribution is counted for the two applications. Targeted searches for the AC conjecture and the canonical model did not find an explicit prior announcement of this particular consequence, and the inspected canonical-model manuscript did not explicitly state the SVC assertion or the AC conjecture's failure. This is only a bounded provenance check, not a historical-priority claim.

## 5. Scope and novelty

* This is a positive relative-consistency deduction from **a proper class of extendibles in ZFC**, not from a single supercompact and not from a Reinhardt cardinal. Reducing the large-cardinal upper bound to one supercompact remains an open part of the authors' program.
* The canonical-model existence and large-cardinal calculations are not new proofs here. Their source is the new author manuscript explicitly cited in §1. The added mathematical ingredient is the precise no-SVC deduction: in particular a general ZF small-forcing measure-extension argument that applies to non-wellorderable forcing posets, and an independent external club calculation specialized to the canonical model.
* The absence of a set forcing restoring AC is strictly the needed sufficient direction. We do not claim that ¬SVC is necessary for nontriviality at any fixed supercompact.
* The embedding verification explains why using an ultrapower of the ω₁ measure without an established Łoś theorem would not by itself have answered the original question.
* Search of the question paper and predecessor, current author's manuscript, and targeted arXiv, Hexagon, public research-solution and repository indexes found the original question but no prior explicit statement of this deduction. Index coverage is not exhaustive (especially for very recent submissions and private work). It would be inappropriate to claim historical priority for either the general obstruction or the implication based on the search alone. The deduction depends on the validity of the cited December 28 manuscript, which is not independently human-verified here. This is a paper proof candidate; no Lean proof is supplied.

## References

* H. Duncan, G. Goldberg, A. Karagila, *Large cardinals, small violations of choice*, [arXiv:2611.05140v1](https://arxiv.org/abs/2611.05140) (2026), Definition 3.1, Fact 2.2, Question 5.2.
* Y. Hayut, A. Karagila, *Critical cardinals*, Israel J. Math. 236 (2020), 449–472, [arXiv:1805.02533](https://arxiv.org/abs/1805.02533).
* Berkeley Inner Model Theory Group (current draft written by G. Goldberg), *A canonical model of set theory*, [author manuscript](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf) (December 2026), Proposition 2.4, Theorems 2.8, 3.7, 3.9, Propositions 3.12 and 3.13.
* A. Blass, *Injectivity, projectivity, and the axiom of choice*, Trans. Amer. Math. Soc. 255 (1979), 31–59, Theorem 4.6, as cited by Duncan–Goldberg–Karagila.

* W. H. Woodin, *In search of Ultimate-L: the 19th Midrasha Mathematicae Lectures*, Bull. Symbolic Logic 23 (2017), 1–109, Definition 3.51 ([published PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/BDBD4F26AC73B54AA7CD76CD5808B957/S1079898616000342a.pdf/div-class-title-in-search-of-ultimate-span-class-italic-l-span-the-19th-midrasha-mathematicae-lectures-div.pdf#page=29)).
