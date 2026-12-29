# Dense-set lists in a fine seed: removing both normality and diamond under 2^κ=κ⁺

**Source.** Tom Benhamou and Gabriel Goldberg, *On Cohen Generic Sets in Supercompact Prikry Extensions*, [arXiv:2611.30821v1](https://arxiv.org/abs/2611.30821v1), 23 November 2026, [§3, Questions 3.4–3.6](https://arxiv.org/html/2611.30821v1#S3.SS1), PDF p.10. The source's Corollary 3.3 assumes ♦(S^κ⁺_κ) and a normal measure on Pκ(κ⁺). Immediately afterwards Question 3.4 asks whether the corresponding universality of κ-closed forcings of size ≤κ⁺ holds for arbitrary fine κ-complete ultrafilters (not necessarily normal), and Question 3.6 asks whether there is a model of GCH in which Add(κ⁺,1) fails to be a projection of κ⁺-supercompact Prikry forcing. We prove universality for **every** fine κ-complete ultrafilter on Pκ(κ⁺) assuming only the local arithmetic 2^κ=κ⁺. In particular this is a negative answer to Question 3.6, and an affirmative answer to the removal-of-normality question in the diamond context of Question 3.4. No diamond is needed. The arithmetic-free version for arbitrary κ-closed forcings of size ≤κ⁺ is not asserted. Remark 3.5 of the source already supplies the obstruction for Add(κ⁺,1) when 2^κ>κ⁺ (and in that situation this Cohen poset is not of size ≤κ⁺).

## 1. Master conditions using a fine seed

Work in ZFC. Let κ be an uncountable cardinal admitting a fine κ-complete ultrafilter U on Pκ(λ) for λ=κ⁺, and assume 2^κ=λ. Let P be a nonempty κ-closed forcing of cardinality at most λ, with the convention that smaller conditions are stronger. Here κ-closed means every decreasing sequence of length <κ has a lower bound, not closure for sequences of length κ. Let j:V→M be the well-founded ultrapower by U, with M transitive. A fine κ-complete measure on Pκ(λ) yields crit(j)=κ: ordinals below κ are fixed by κ-completeness, and s=[id]_U contains j``λ while M thinks |s|<j(κ); if j fixed κ then the latter would give |s|<κ externally, contrary to containing λ distinct j(α)'s. In particular κ is measurable by the measure derived at κ and thus strongly inaccessible. The seed s satisfies

    s∈(P_{j(κ)}(j(λ)))^M,  j``λ⊆s.

These are the only fine-seed properties needed below. No equality s=j``λ is assumed. In particular, no λ-sequence closure of M is used.

Identify P via an arbitrary bijection with a subset of λ, retaining its ordering. For α<λ write P_α=P∩α with the inherited partial order. Given p∈P, one may replace P by its cone P/p={q∈P:q≤p}, which has the same size bound and the same closure. Apply the following argument to this cone to obtain the version for dense open sets below p.

### Local closure on a club

κ^{<κ}=κ since κ is inaccessible. For every β<λ there are at most κ decreasing sequences of length <κ in P∩β. Choose a lower bound in P for every such sequence (including a nonempty choice for the empty sequence). Their labels form a subset of λ of size at most κ and are therefore bounded in λ, since λ=κ⁺ is regular. Choose F(β)<λ strictly above the labels of all the chosen lower bounds (and above β). Let E be the club of nonzero limit α<λ closed under F, discarding a bounded initial segment so that P∩α is nonempty for every α∈E. Set T=E∩{α<λ:cf(α)=κ}. This set is stationary and unbounded in λ.

If α∈T and ⟨p_i:i<η⟩ is decreasing in P_α with η<κ, the sequence of labels is bounded by some β<α because cf(α)=κ. Its chosen lower bound has label below F(β)<α, hence belongs to P_α. Thus each P_α, α∈T, is genuinely κ-closed, and nonempty.

For each α∈T the family of all dense open subsets of P_α has size at most 2^{|P_α|}≤2^κ=λ. It is nonempty because P_α itself is dense open. Choose simultaneously, using AC, a list L(α,ξ) for ξ<λ containing every dense open subset of P_α, with repetitions if necessary. This defines a single ground-model function L:T×λ→V. For every α∈T and ξ<λ, L(α,ξ) is dense open in P_α.

If D is any dense open subset of P, then there is a club E_D⊆λ such that D∩α is dense open in P_α for every α∈E_D: choose for each q∈P an extension d(q)∈D, and take a club of α closed under this choice function on the ordinal labels. Openness is inherited. Consequently there are α∈T and ξ<λ such that

    L(α,ξ)=D∩α.

Indeed T∩E_D is nonempty. Notice that each D may choose its own α and ξ, while the table L was fixed before D. This identity replaces the use of a diamond guess.

### Internal construction in M

By elementarity, for every β∈j(T), the partial order j(P)∩β is nonempty and j(κ)-closed in M. For every ξ<j(λ), j(L)(β,ξ) is dense open in that partial order in M.

In M consider the set of pairs

    I=(s∩j(T))×s,

with lexicographic well-order, in which the first components are in increasing ordinal order and, for each first component, the second components are in increasing ordinal order. It is a set of M-cardinality <j(κ), because M thinks |s|<j(κ) and j(κ) is an infinite cardinal. Its lexicographic order type also is <j(κ), since j(κ) is an initial ordinal in M. The order is nonempty since s contains j``λ and T is nonempty. Within M, recurse along I to choose conditions q_{β,ξ} such that

    q_{β,ξ} ∈ j(L)(β,ξ) ⊆ j(P)∩β,

and each newly chosen q_{β,ξ} is below all previously chosen conditions. At any pair (β,ξ), all earlier first components γ satisfy γ≤β. Every earlier q_{γ,ζ} has ordinal label <γ≤β, hence belongs to j(P)∩β. The earlier decreasing sequence has order type <j(κ). The **local** j(κ)-closure in M supplies a lower bound in j(P)∩β; in the empty case choose any condition there. Density of j(L)(β,ξ) in that poset supplies the next condition below it. Replacement and Choice in M carry out the recursion on I. After all pairs are treated, the full j(κ)-closure of j(P) in M yields a single q_∗∈j(P) below every q_{β,ξ}.

Now let D⊆P be arbitrary dense open in V. Fix α∈T and ξ<λ with L(α,ξ)=D∩α. By fineness, j(α) and j(ξ) both belong to s. The corresponding pair occurs in I, and

    q_{j(α),j(ξ)} ∈ j(L)(j(α),j(ξ))
                        = j(D∩α)
                        = j(D)∩j(α) ⊆ j(D).

Since j(D) is open in j(P), the final lower bound q_∗ belongs to j(D). This holds for **all** ground-model dense open D without requiring their collection or its image under j to be a set of M. The construction itself used only two ground-model objects T,L and the small seed s, and takes place entirely inside M. Therefore

    ⋂{j(D): D dense open in P} ≠ ∅.

Applying exactly the same argument to each cone P/p gives

    ∀p∈P,  ⋂{j(D): D∈D_p(P)} ≠ ∅,

where D_p(P) denotes the dense open sets below p in Benhamou–Goldberg's Theorem 2.20. The witness may be chosen below j(p). **One ultrapower suffices**; there is no need to iterate U. The conclusion applies to all fine U, including nonnormal U, and nowhere invokes diamond.

## 2. Passage to tree-Prikry projections, including the strict Boolean-completion sense

The source's [Theorem 2.20](https://arxiv.org/html/2611.30821v1#Thmthm2.20) (Benhamou–Thei–Weltsch) characterizes κ-distributive forcing notions of size ≤λ that are weak projections with dense image of Pr_T(U): for every p in the target, some finite iterate j_{U^n} must have a common element in the images of all dense open sets below p. Our result above establishes this with n=1. The κ-distributivity hypothesis follows from the assumed κ-closure by descending recursion meeting fewer than κ many dense sets. The λ-strong compactness hypothesis also holds because the given U is fine and κ-complete on Pκ(λ). Thus Theorem 2.20 yields a weak projection π:Pr_T(U)→P with dense image.

For completeness, this implies a strict projection onto the Boolean completion of P as in the source's Proposition 2.3, not just an unspecified intermediate generic extension. Let R=Pr_T(U), B=RO(P), and C=RO(R), using their positive parts for forcing. Let G_R denote the canonical R-generic; monotonicity of π makes the upward closure of π[G_R] a directed filter. The weak projection lifting property ensures that this filter meets every ground-model dense open subset D of P: below any r∈R one has p*≤π(r) below which π[R/r] is dense, so choose d≤p* in D and extend r to r' with π(r')≤d. Thus R forces a P-generic filter H, and the corresponding B-generic ultrafilter determines a homomorphism e:B→C by e(b)=||b∈H||_C. Finite Boolean operations are preserved because H is an ultrafilter. Arbitrary joins are preserved because a V-generic ultrafilter containing a join of a ground-model family must contain some member of it (take a maximal antichain refining that family together with the complement of its join). Since π[R] is dense in P, for each b>0 in B there is r∈R with π(r)≤b, and then r forces b∈H, so e(b)>0. Therefore e is an injective complete Boolean homomorphism.

In particular π_B:R→B^+, defined by

    π_B(r)=∧{b∈B: [r]_C ≤ e(b)},

is the canonical strict projection to the Boolean completion: completeness gives [r]_C≤e(π_B(r)), hence π_B(r)>0, it is monotone and sends top to top. If 0<b≤π_B(r), then [r]_C∧e(b)>0, for otherwise [r]_C≤e(¬b), contradicting 0<b≤π_B(r). A condition r'≤r below e(b) exists by density of R in C (and passing to a compatible stronger condition in the raw forcing if necessary). Then π_B(r')≤b. This verifies precisely the strict lifting condition in Definition 2.1 / Proposition 2.3 of the source. We claim a strict projection in this Boolean-completion sense, or equivalently a complete embedding of the target Boolean algebra into that of Pr_T(U); no claim about the achievement of the same strict map into every possible raw presentation of P is needed. The weak projection with dense image into P itself also holds by Theorem 2.20.

## 3. Exact consequences for the two questions

**Question 3.6 (negative).** In any model of ZFC+GCH, take any normal fine κ-complete ultrafilter U on Pκ(κ⁺). We have 2^κ=κ⁺. The poset Add(κ⁺,1) of binary partial functions on κ⁺ of domain size <κ⁺ is κ⁺-closed, hence κ-closed. Its size is κ⁺, since (κ⁺)^{<κ⁺}=(2^κ)^κ=2^κ=κ⁺, and the binary labels do not increase this size. By §§1–2 it is a projection (strict in the Boolean-completion sense, weak with dense image in the given presentation) of Pr_T(U). For a normal fine ultrafilter, the source identifies its tree-Prikry presentation with the ordinary supercompact Prikry forcing. Hence there is **no** model of GCH with the counterexample requested in Question 3.6, regardless of failure of ♦(S^κ⁺_κ). More strongly, this works at every κ satisfying the single local equality 2^κ=κ⁺ and for any fine κ-complete U on Pκ(κ⁺), not only normal U.

**Question 3.4 (affirmative for the context of Corollary 3.3).** The source presents Question 3.4 immediately after Corollary 3.3, which assumes ♦(S^κ⁺_κ), and explicitly frames it as removing normality. That diamond assumption implies 2^κ=κ⁺: for any subset A⊆κ, apply the guessing sequence to A as a subset of κ⁺ at an α>κ and recover A by restriction to κ, so the sequence has at most κ⁺ many possible A. Cantor gives the opposite inequality. The proof therefore answers the normality-removal issue, and in fact weakens the context from diamond to 2^κ=κ⁺. For clarity, if Question 3.4 is interpreted as additionally dropping all preceding arithmetic assumptions and considering arbitrary κ-closed forcings of size ≤κ⁺, this note does **not** answer that wider version when 2^κ>κ⁺. The source's Remark 3.5 covers the separate larger-cardinality Add(κ⁺,1) obstruction in that case; it is not claimed new. The full answer to Question 3.6 is independent of this ambiguity.

## 4. Source and novelty audit

Prior theorem credited: Benhamou–Thei–Weltsch, *On the Intermediate Models of Strongly Compact Prikry Forcing* ([arXiv:2605.09161](https://arxiv.org/abs/2605.09161)), the characterization cited as Theorem 2.20 in Benhamou–Goldberg. The source's Theorem 3.2 uses a Woodin-style diamond construction through a normal measure factor and the κ⁺-sequence closure of the normal supercompact ultrapower; Corollary 3.3 assumes both diamond and normality. The new argument works directly with the fine seed, uses two coordinates to enumerate all local dense open sets (rather than discover a particular one through diamond), and uses closure only in M of short sequences already belonging to M. It neither reproves nor claims novelty for the projection characterization or the source's known arithmetic obstruction.

Searches conducted 29 December 2026: exact source version at arXiv, question-number/title searches for the paper with “Question 3.4”, “Question 3.6”, “fine ultrafilter”, “tree Prikry”, “diamond”, and publication/author follow-ups; the original paper is currently v1 and still lists both questions. The public repository's current main searched by source identifier 2611.30821, full paper title, “supercompact Prikry diamond”, and “fine ultrafilter master condition”; no existing proof of these questions found (an unrelated Lücke–Schindler–Schlicht Q7.7 audit merely references the source's §4 Cohen/club construction). Direct Hexagon search of arXiv identifier and paper-title variants returned no works in the parallel source audit. This is a candidate paper proof, independently audited (including the internal local-closure recursion, finite seed size, cone construction, and strict Boolean projection), not a claim of universal first discovery or Lean verification.

**Proposed importance:** 4.5/5. The primary completed question Q3.6 removes a combinatorial assumption from a structural theorem on generic intermediate extensions of supercompact Prikry forcing, for a paper which is explicitly about the role of cardinal arithmetic and the class of projection subforcings. The stronger master-condition statement eliminates normality in Q3.4's stated context as well. Count Q3.6 fully; record Q3.4 contextual normality branch with precise arithmetic scope and do not count any unresolved arithmetic-free extension.


## 5. Further strengthening: the entire strategically closed / diagonally distributive class

The same fine-seed idea also works with the paper's more general model game (Definition 3.7 and Theorem 3.9), not only the honest local-closure proof in §1. We give the details separately so that the direct proof of the two questions above does not depend on the game argument.

**Theorem.** Let κ carry a fine κ-complete ultrafilter U on Pκ(λ), with λ>κ regular and

    λ^{<κ}=λ,   μ^{<κ}<λ for every cardinal μ<λ.

Suppose P is a <κ-diagonally distributive forcing notion in the precise sense of [Benhamou–Goldberg Definition 3.7](https://arxiv.org/html/2611.30821v1#S3.SS2), of size ≤λ. If either

    (a) ♦(S^λ_{≥κ}) holds, or
    (b) 2^μ≤λ for every cardinal μ<λ,

then for every p∈P, one ultrapower by U supplies a common element of j_U``D_p(P). Consequently P is a weak projection with dense image of Pr_T(U) and a strict projection in the Boolean-completion sense of §2.

The source's hypotheses for Main Theorem 1 and Theorem 3.9 (λ regular and not the successor of a singular of cofinality <κ) give the displayed closure arithmetic by the Solovay cardinal-arithmetic fact cited in their footnote 5: if κ is δ-strongly compact and cf δ≥κ then δ^{<κ}=δ. Indeed, for μ<λ of cofinality ≥κ this gives μ^{<κ}=μ; if μ≥κ has cofinality <κ, then μ⁺<λ and μ^{<κ}≤(μ⁺)^{<κ}=μ⁺<λ; for μ<κ the inaccessibility of κ suffices. λ itself has cofinality ≥κ. Thus (a) removes normality from the **full** Main Theorem 1 under its original arithmetic/diamond hypotheses. At λ=κ⁺ the closure arithmetic always holds because κ^{<κ}=κ, and 2^κ=κ⁺ implies (b), so the removal of both normality and diamond extends to the full diagonally distributive class there. We do not assert (b) under GCH for λ a successor of a singular of cofinality <κ because the preceding closure arithmetic may fail in that case.

### 5.1 The elementary-model sequence

As before use ordinal labels to regard P as a subset of λ. Fix p∈P, and choose θ regular and sufficiently large that the definition of <κ-diagonal distributivity applies to H_θ. Choose X≺H_θ with cardinality λ, λ⊆X, {P,p,κ+1}⊆X, and X^{<κ}⊆X. This is possible using λ^{<κ}=λ: repeatedly add all <κ-sequences of the previously chosen substructure and take an elementary hull of size λ, for κ many stages. Regularity of κ implies closure at the final union. Choose θ>λ sufficiently large to keep those sequences inside H_θ.

Construct a ⊆-increasing sequence ⟨N_α:α<λ⟩ of elementary submodels of H_θ contained in X, of cardinality <λ, with:

* N_0 contains P,p,κ+1 and every ordinal ≤κ;
* if α is a limit with cf α≥κ, then N_α=⋃_{γ<α}N_γ;
* for every α>0, (⋃_{γ<α}N_γ)^{<κ}⊆N_α;
* every γ<λ belongs to N_{γ+1}.

For a stage that is not a limit of cofinality ≥κ, the union of earlier models has cardinality μ<λ, by regularity of λ. Its <κ-sequences have cardinality <λ by the assumed arithmetic (enlarging μ to an infinite cardinal as needed), and they all belong to X. Include these sequences, the union itself pointwise, and the preceding ordinal if the stage is a successor, in an elementary hull in X of size <λ. At a limit of cofinality ≥κ, take the union; the required <κ-sequence closure of the union of the earlier models follows because each such sequence has all entries in some earlier N_γ, and can then be placed into N_{γ+1}⊆N_α. Standard elementary-chain and cardinality arguments give the other requirements, including the displayed inclusion of ordinals.

Let C be the club of nonzero limit α<λ closed under the function γ↦sup(N_γ∩λ)+1, discarding the bounded initial segment up to the label of p. At every α∈T:=C∩S^λ_{≥κ}, continuity gives N_α∩λ⊆α; the requirement γ∈N_{γ+1} yields the opposite inclusion. In particular N_α∩P=P∩α and p∈N_α∩P. Also N_α^{<κ}⊆N_α by the preceding union argument. Notice that **the models at these particular indices are themselves <κ-closed**. This fact will allow a model to occur several times in the game. The set T is stationary: S^λ_κ is stationary for regular λ>κ, and is a subset of S^λ_{≥κ}.

For each D dense open below p in P, there is a ground-model club C_D such that D∩α is dense open below p in P∩α for every α∈C_D∩T, by the same closure function for a choice of extensions as in §1.

### 5.2 The short playable sequence in the fine ultrapower

Let j:V→M and s=[id]_U be as in §1 (with this λ). Work entirely in M for the construction. By elementarity, for each β∈j(T), the model j(N)_β is an elementary submodel of H_{j(θ)}^M, contains j(κ)+1 pointwise and j(P),j(p), intersects j(λ) in the ordinal β, and is closed in M under <j(κ)-sequences of its elements. These models are ⊆-increasing with β. No closure of M itself under λ-sequences is required.

In case (a), choose a ground-model diamond sequence A_α on S^λ_{≥κ}; use the increasing sequence of indices β∈s∩j(T), and at each β consider the guess j(A)_β.

In case (b), choose in V, for each α∈T, a λ-long list L(α,ξ) (ξ<λ) of all dense open subsets below p in P∩α, as these are at most 2^{|α|}≤λ in number; repetitions are allowed. Use the lexicographic sequence of pairs (β,ξ)∈(s∩j(T))×s and at each pair use the guess j(L)(β,ξ). In this case the model j(N)_β occurs repeatedly (once for each ξ∈s).

In either case the entire index set and its enumeration belong to M and have order type γ<j(κ) in M because M thinks |s|<j(κ). The corresponding sequence of models is ⊆-increasing (not required to be strictly increasing). It satisfies the source's three conditions for a (j(κ),j(p),j(P))-playful sequence: the length condition; for each stage, the previous models lie inside the present one, whose own <j(κ)-sequence closure yields the required closure of the union of all earlier models; and the first model contains j(κ)+1,j(P),j(p) as required. Repetitions in (b) therefore do not cause a gap. In particular this is a **playful sequence belonging to M**, unlike trying to use the possibly external sequence j``⟨N_α⟩.

By elementarity from the assumed diagonal distributivity, in M Bad has no winning strategy in the associated game of length γ, played in the cone below j(p) with moves in the designated model at each stage. Define a particular strategy for Bad inside M: after Good's legal move r at the stage corresponding to β (or (β,ξ)), if the designated guess is dense open below j(p) in j(P)∩β, choose a legal q≤r belonging to that guess. This is possible because Good's move lies in j(P)∩j(N)_β=j(P)∩β below j(p). If the guess is not such a dense set, let q=r. Case (b) guarantees all guesses are dense by elementarity. A well-order chosen in M makes these instructions a strategy there.

Because this strategy is not winning, there is in M a run following it in which Good wins. By the source's definition, the run survives all γ stages and the sequence of Good's moves has a lower bound q_* in j(P). This q_* is below every Bad move except possibly the very last one if the length γ is a successor: the next Good move is below each earlier Bad move. To avoid this endpoint problem, append **one more occurrence of the final model** after the game when γ is a successor (there is a final model then), let Bad play identity at that additional stage, and invoke diagonal distributivity for length γ+1<j(κ). The resulting sequence remains playful, by closure of the final model. When γ is a limit, no extra stage is needed. Thus we have a lower bound below **every designated guess-hit Bad move** in the original index list. The additional Good stage (if any) is a legitimate use of the game and does not require any stronger closure assumption.

Finally take a ground-model D dense open below p in P. In case (a), the diamond guessing property chooses α∈T∩C_D with A_α=D∩α. Since j(α)∈s, the stage β=j(α) occurs and its guess is j(D∩α). In case (b) choose any α∈T∩C_D and let ξ<λ list D∩α; both j(α),j(ξ) lie in s, so the corresponding guess at their pair is also j(D∩α). In either case Bad's move belongs to j(D), hence the lower bound q_*∈j(D). All D are treated in one short run in M. Therefore q_*∈⋂j``D_p(P).

### 5.3 Passage to the original Main Theorem 1 class

For clarity, the two general implications used by the source's Proposition 3.11 need no extra large-cardinal assumption in this setting. A <κ-strategically closed forcing is <κ-diagonally distributive: for a playful sequence of length γ<κ, in the first model choose the family of Good's winning strategies for the original unconstrained games below p of each length <κ (the family exists in H_θ for sufficiently large θ and is in the first model by elementarity). Since γ+1<κ is in the first model, select its strategy. At each stage i<γ, the history of length <κ belongs to the current model by the playful closure property, and the strategy and parameters lie there by inclusion. Its next Good move therefore lies in the current model by elementarity, is legal, and agrees with the unconstrained winning strategy. Survival through the hypothetical next stage γ gives the lower bound for Good's sequence, so this wins the playful game. No use of determinacy is made. Conversely a <κ-diagonally distributive poset is κ-distributive: for any fewer than κ dense open sets and starting p, use a constant sufficiently large <κ-closed elementary model of H_θ containing all data (or H_θ itself for regular θ>κ); this is a playful sequence, and a Bad strategy meeting the specified dense sets has a Good-winning counterplay. As above, append an additional final stage to ensure the resulting lower bound is below each Bad move. The lower bound meets all the given dense open sets.

Therefore Theorem 2.20 applies to the class in this section, and the strict Boolean-completion projection follows as in §2. This is a further strengthening of the same source result, not an additional counted original question.
