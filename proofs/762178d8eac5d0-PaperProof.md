# Simultaneous generic extendibility of ω₁ and ω₂

**Source.** Toshimichi Usuba, *Generically Extendible Cardinals*, Notre Dame Journal of Formal Logic 66(3), 2025, DOI [10.1215/00294527-2025-0005](https://doi.org/10.1215/00294527-2025-0005), preprint [arXiv:2209.12144v5, Question 3.12, p. 10](https://arxiv.org/pdf/2209.12144v5#page=10), asks whether two virtually extendible cardinals suffice to force both ω₁ and ω₂ generically extendible. We answer affirmatively, by proving a supplemental preservation theorem for subcomplete forcing when the ground has arbitrarily large inaccessible cardinals. The additional ground hypothesis is available in the intended application.

This is a ZFC forcing theorem. We use Usuba's Definition 1.1, Proposition 2.6 and Theorem 3.9, the ordinary lifting lemma, and Jensen's definition of subcompleteness. In particular we do not assume an indestructibility theorem for generic extendibility under subcomplete forcing.

## 1. Preliminaries: a full model containing prescribed rank segments

A transitive set M is full if there is a level L_δ(M) satisfying ZFC without Power Set (with Collection), in which M is regular in the sense that the range of every function f:x→M in L_δ(M) with x∈M belongs to M. See Kaethe Minden, [*On Subcomplete Forcing*, arXiv:1705.00386](https://arxiv.org/abs/1705.00386), Definition 1.2.6. For inner L[B] where B is a set of ordinals we use the usual relativized constructible hierarchy.

**Lemma 1.** Work in a ZFC universe V with arbitrarily large inaccessible cardinals. For every ordinal α and every regular uncountable θ one can choose an ordinal η, a set B⊆η, and an inaccessible τ>η,α,θ, with
\[
 M=L_\tau[B]=H_\tau^{L[B]},
 \qquad V_{\alpha+\omega}^V\subseteq M,
 \quad H_\theta^V\subseteq M,
\]
such that B∈M, M is full, and |M|^V=τ. The witness to fullness remains a witness in every set-forcing extension of V, and can be placed inside a sufficiently large rank segment.

**Proof.** Enlarge the rank being coded, if needed, to include H_θ^V (which is contained in V_θ because θ is regular). Use Choice to encode the transitive set V_σ^V for σ>α+ω,θ as a well-founded extensional relation on an ordinal of size |V_σ^V|, and encode that relation by a set B of ordinals below some η. Its unique transitive collapse is absolute, so V_σ^V belongs to L[B] and L[B] contains all its elements. Choose τ inaccessible in V, exceeding all these bounds and the hereditary size of V_σ^V. Inaccessibility is downward absolute to the inner model L[B]. The relativized constructible hierarchy satisfies L_τ[B]=H_τ^{L[B]}, since B is bounded strictly below τ. Here and below H_τ is computed with hereditary cardinality strictly less than τ. For completeness, this identity follows by the elementary-hull argument: for x∈H_τ^{L[B]}, choose in L[B] a regular μ large enough for H_μ to contain a hierarchy witnessing that x is constructible relative to B; take an elementary submodel of H_μ of size <τ containing TC({x,B}) pointwise, x and B. Its collapse fixes x and B and witnesses x∈L_ξ[B] at some ξ<τ. The hierarchy up to each witnessed stage is absolute between transitive ZFC-minus-Power-Set models by recursion and set satisfaction. The reverse inclusion follows by the usual size bound on the stages L_ξ[B] for ξ<τ. The chosen M therefore contains V_σ^V, B, and the required rank segment and H_θ^V. Since τ is also inaccessible in V, M⊂V_τ^V and contains all ordinals below τ, so |M|^V=τ.

Because B∈M and M∈L[B], the constructible universe over the transitive base M, denoted L(M), is exactly L[B]. Indeed L(M) is contained in L[B] by its construction, and contains B and every ordinal; the construction of L[B] can be carried out inside L(M). In particular the full class L(M) satisfies ZFC. Choose a higher inaccessible δ>τ in V. Within L[B], the same elementary-hull argument establishes
\[
 L_\delta(M)=H_\delta^{L[B]}.
\]
To spell out the one difference from the preceding argument, use a hull containing TC({M,x}) pointwise; this still has size <δ because |M|^{L[B]}=τ<δ and x∈H_δ^{L[B]}. Its collapse fixes the transitive base M, and the obtained hierarchy witness has ordinal length <δ. Conversely the stages of the hierarchy over M at indices <δ are transitive sets of size <δ, beginning with TC({M}), by regularity of δ, so their elements belong to H_δ^{L[B]}. Thus L_δ(M) is a transitive model of ZFC minus Power Set. Since M=H_τ^{L[B]} and τ is regular in L[B], every function in H_δ^{L[B]} with domain x∈M and range in M has range of hereditary size <τ in L[B]. This proves regularity of M in L_δ(M).

Both the relativized hierarchy L_δ(M) over the fixed transitive base and its first-order satisfaction are absolute to any set-generic extension of V, since the levels are constructed by recursion using first-order definability over fixed sets. Regularity here refers only to functions already belonging to this fixed model, not new functions in the forcing extension. Thus the same witness works after forcing. Choose a bound on the ranks of M, δ, L_δ(M), and the sequence witnessing the hierarchy, and place them inside any sufficiently tall ambient rank segment. ∎

We will use the following standard formulation of Jensen subcompleteness (Minden, [Definition 2.2.2, printed pp. 29–30](https://arxiv.org/pdf/1705.00386#page=37); see also Gunter Fuchs, [*Closure properties of parametric subcompleteness*, §2](https://www.math.csi.cuny.edu/~fuchs/ParametricSubcompleteness.pdf#page=2)). A verifier θ for a subcomplete forcing P is a sufficiently large cardinal with P∈H_θ such that for every N=L_τ[A]⊨ZFC⁻ with τ>θ and H_θ⊆N, every elementary σ:\bar N→N from a countable full transitive model with θ,P, and any designated parameter s in its range, and every \bar P-generic \bar G over \bar N, a condition in P forces an elementary σ' from the same \bar N to the same N with the same images of θ,P,s and σ'“\bar G⊆G. The definition also asks for equality of certain Skolem hulls, which is not needed below. All four standard requirements are available when invoking the definition.

We record one locality detail. If P is subcomplete in V and θ verifies its subcompleteness, then for every inaccessible γ>θ large enough to contain P and θ, V_γ^V also satisfies that θ verifies subcompleteness of P. Indeed any proposed test inside V_γ is an actual test in V: the hereditary set H_θ is correct, the transitive models and elementary maps are sets, the model witnessing fullness is fixed, and genericity over the countable transitive model is quantified over its dense sets. The subcompleteness conclusion in V gives a condition q∈P, hence in V_γ. The forcing assertion about existence of the modified embedding into N is absolute between V and V_γ for these set parameters. One way to see this is to force with P: inaccessibility of γ ensures V_γ^V[G]=V_γ^{V[G]}, because |P|<γ and the names for sets of rank <γ can be chosen with ranks <γ. All candidate embeddings are subsets of \bar N×N, of rank below γ, and all subsidiary requirements, including the Skolem hull equality calculated in fixed N, are assertions about fixed set structures and sets of rank below γ. Thus a global forcing statement implies the same statement internally. Equivalently one can use the recursive forcing theorem on names of these bounded ranks. This argument does not assert that a verifier in an arbitrary rank model is a verifier in V, which would be a stronger and unnecessary claim.

## 2. Preservation theorem

**Theorem.** Suppose V has arbitrarily large inaccessible cardinals and κ=ω₁^V is generically extendible in Usuba's sense. Then every subcomplete forcing P preserves the generic extendibility of κ (which remains ω₁).

**Proof.** By the usual preservation theorem for subcomplete forcing, κ stays ω₁. We prove the claimed preservation by contradiction to any condition forcing failure. Equivalently, given a ground ordinal a>κ and p∈P, we show there is a V-generic g⊆P containing p for which κ has the desired generic embedding at a in V[g]. These statements for every a and p imply the full preservation theorem by the forcing theorem: a condition forcing a counterexample ordinal can be refined to decide that ordinal.

Let θ be a verifier for P's subcompleteness, chosen large enough that P∈H_θ. Choose an inaccessible α>a,θ in V, and apply Lemma 1 to obtain M=L_τ[B] as above, with its fullness witness available in a sufficiently large rank segment. Ensure V_{α+ω}^V⊆M. Choose an inaccessible γ>τ,δ and sufficiently large to satisfy the following requirements:
- all the fixed objects used in the construction of M, including a bijection of τ with M and the fullness witness and its hierarchy, belong to V_γ;
- V_γ computes the stated construction of M correctly, H_θ^V⊆M, V_{α+ω}^V⊆M, and the assertion that θ verifies subcompleteness of P, by the preceding locality observation.

By generic extendibility, take a set-forcing extension W=V[h] containing an elementary embedding
\[
 j:V_\gamma^V\longrightarrow V_\beta^W
\]
with critical point κ and j(κ)>γ. Put Z=V_β^W. Since γ is inaccessible in V, the source satisfies ZFC, hence Z does too. In particular its ordinal height β is a limit ordinal. By elementarity, Z satisfies
\[
 j(\kappa)=\omega_1^Z,\qquad
 j(\theta)\text{ verifies the subcompleteness of }j(P).
\]
The first equality also implies that every ordinal ≤γ is countable in Z, since γ<j(κ). The ground bijection of τ with M belongs to Z: it has rank <γ<β and is in V⊆W. Hence M is countable in Z. The fullness witness from Lemma 1 is the same one in W and belongs to Z, and the relative constructible hierarchy and its set satisfaction are absolute to Z. Thus Z regards M as full.

In Z form
\[
 N=j(M)=L_{j(\tau)}[j(B)]^Z,
 \qquad \sigma=j\restriction M:M\longrightarrow N.
\]
Both are elements of Z: N∈Z by definition, and σ is a subset of M×N whose rank is strictly below β, since M,N∈Z and β is a limit ordinal. The restriction is elementary because the assertion of satisfaction of any first-order formula in the set M is absolute, and elementarity of j preserves this assertion for j(M). Moreover, by elementarity,
\[
 H_{j(\theta)}^Z\subseteq N,\qquad
 V_{j(\alpha)+\omega}^Z\subseteq N ,
\]
and N is a transitive model of ZFC with ordinal height j(τ)>j(θ). Here N is of exactly the relativized constructible form required by the definition, and its structure and set satisfaction are computed correctly in Z. The parameter j(B) is a set of ordinals bounded below j(τ), not a new predicate external to the target. The image of θ under σ is j(θ) and the image of P is j(P). Fix the additional finite tuple s=(κ,α); its image is (j(κ),j(α)).

Because M is countable in Z, Z can choose an M-generic filter g⊆P containing p by the countable dense-set construction. This g belongs to Z⊆W and is genuinely V-generic for P: every dense subset of P in V has rank <α and belongs to V_α^V⊆M, and density in the fixed poset is absolute. Conversely P in M is the same poset with all its conditions and its order.

Now **inside the larger target Z**, apply the definition of subcompleteness, with j(θ) as verifier, j(P) as forcing, N as coded target, M as full countable source, σ as the initial elementary embedding, and g as the source generic. These are all sets of Z and satisfy its hypotheses. It gives a condition q∈j(P) forcing, in Z, an elementary σ':M→N with
\[
 \sigma'(\theta,P,s)=(j(\theta),j(P),j(s)),
 \qquad \sigma'“g\subseteq G',
\]
together with the standard Skolem-hull agreement. We need only the displayed conditions.

Take a W-generic G'⊆j(P) containing q. It is also Z-generic since j(P) is the same poset in both models and Z's dense sets are W's dense sets. By the forcing theorem in Z and the usual lifting criterion, Z[G']⊆W[G'] contains an elementary lifted embedding
\[
 \widehat\sigma:M[g]\longrightarrow N[G']
\]
preserving those images and extending σ'. The intermediate universe V[g] is a ZFC set-forcing extension of V, lies inside W[G'], and W[G'] itself is a set-forcing extension of V. By the intermediate model theorem W[G'] is a set-forcing extension of V[g].

We check carefully that restriction of the lift has the rank-target form required in Usuba's Definition 1.1, not just an arbitrary transitive target. In the source, α is inaccessible, P∈V_α^V, and M contains V_{α+ω}^V, so every P-name needed to evaluate a set of rank <α in V[g] can be chosen in V_α^V⊆M. In particular
\[
 (V_\alpha)^{M[g]}=V_\alpha^{V[g]}.
\]
This follows either by induction on names and ranks or the standard equality V_α^V[g]=V_α^{V[g]} for inaccessible α and small forcing. The image ordinal j(α) is inaccessible in Z by elementarity and is inaccessible in W as well: the full rank Z includes every subset of smaller ordinals and every alleged short cofinal map to j(α), since j(α)+ω<β. Also j(P)∈V_{j(α)}^Z, and every set of rank <j(α)+ω in W lies in N. Applying the same name-rank argument in W,
\[
 (V_{j(\alpha)})^{N[G']}=V_{j(\alpha)}^{W[G']}.
\]
The equality does not require j(P) to be subcomplete in W, since it is a small forcing relative to the inaccessible ordinal j(α); subcompleteness has already been used solely inside Z.

The lifted map sends α to j(α) by the fixed parameter requirement. Restricting it to the internal V_α therefore gives, by elementarity applied to set satisfaction, an elementary embedding
\[
 k:V_\alpha^{V[g]}\longrightarrow V_{j(\alpha)}^{W[G']}.
\]
Its critical point is κ. Indeed the modified embedding σ' fixes every ordinal ξ<κ, because M has the actual ω₁^V and every such ordinal is countable in M; elementary embeddings between transitive models fix the countable ordinals of their domain by induction, using a surjection from ω for each ξ<κ. Its image of κ is the prescribed j(κ)>γ, and the lift extends it on all ground ordinals.

Finally restrict k to V_a^{V[g]}. Since a<α, both the source's internal V_a and the target's internal V_{k(a)} are the actual rank segments of their respective universes. This yields a set-forcing witness over V[g] to generic a-extendibility of κ, with k(κ)=j(κ)>a. As explained at the start, the arbitrariness of p and a proves that P forces generic extendibility of κ. ∎

## 3. The two-cardinal application

Suppose κ<λ are virtually extendible cardinals in an arbitrary ground V. Let H be generic for Coll(ω,<κ). By Usuba's Proposition 2.6, in V[H] the cardinal κ=ω₁ is generically extendible.

The larger λ remains virtually extendible. For clarity, before forcing, Usuba's Claim 3.2 applied to virtual λ gives arbitrarily large inaccessible ordinals in V. For any prescribed target domain rank, choose an inaccessible α above it, λ, and the rank of Coll(ω,<κ), and use a virtual λ-extendibility embedding on V_{α+ω}^V. Its image of α is an inaccessible in V: the larger target rank contains all subsets and possible cofinal maps relevant to checking this. Restrict the embedding to V_α^V→V_{j(α)}^V. It fixes the small poset Coll(ω,<κ) and all its conditions. By taking the virtual-witness forcing generic over V[H], which is the mutually generic product situation for the two ground forcings, the embedding lifts through H on both sides. The exact rank identities for small forcing below the two inaccessible ordinals give a virtual embedding into a rank segment of V[H]. Restricting to the prescribed domain rank proves preservation of virtual λ. This small-forcing preservation is also explicitly invoked by Usuba in his Corollary 7.12. Consequently V[H] has arbitrarily large inaccessible cardinals, either by the original proper class of inaccessibles preserved by small forcing above κ or by Claim 3.2 applied to virtual λ in V[H]. Moreover the initial Lévy collapse gives CH since κ was inaccessible in V.

Now use the forcing of Usuba's Theorem 3.9 over V[H], applied to λ. This is his revised countable support iteration of subcomplete forcings (including Namba forcing under CH), proved subcomplete using Facts 3.5–3.8. In its extension λ becomes ω₂ and is generically extendible. By the preservation theorem of §2 the original κ remains generically extendible, and subcompleteness preserves its identification with ω₁. Thus the final set-forcing extension of the original V satisfies that **both ω₁ and ω₂ are generically extendible**. This is precisely an affirmative solution to Question 3.12.

## 4. Scope and provenance

The proof accepts the original source's subcomplete-iteration result, and is not a reconstruction of the iteration. Its new step is the preservation theorem for ω₁: a generic extension giving a rank-to-rank embedding is used as a larger internal universe in which to invoke Jensen's subcompleteness definition, on a smaller, explicit full coded source. No absoluteness of subcompleteness from that large target to the outer ambient universe is asserted.

The source's Proposition 5.3 establishes preservation under proper forcing, not under subcomplete forcing (which includes nonproper Namba forcing). The argument above uses Jensen's specific modified-embedding clause to treat the latter. We make no claim about the generic extendibility of larger cardinals under <κ-closed forcing (Usuba Question 5.4), or its preservation under arbitrary forcing preserving ω₁. The proper-class-inaccessibles hypothesis of the supplemental theorem is essential to its present proof, although it is available in the complete solution of Question 3.12.

**Independent audit and bounded novelty search (29 December 2026).** Independent mathematical checks of the coded full-model construction, downward locality of the verifier, internal invocation of subcompleteness, genericity and lifting, and actual rank-segment restriction found no remaining gap. Source question checked in arXiv v5 (not v1), and the journal DOI was confirmed. Targeted web searches for the exact question, generic extendibility and subcompleteness, and subsequent author work found no matching proof; direct Hexagon searches for the identifier and those topics returned zero works. Latest repository main was checked for duplicates. This remains a candidate paper proof, not a claim of exhaustive priority, external peer review or Lean verification.

## Further strengthening

The [independently audited supplement](paper/SubproperPreservation.md) removes the proper-class-inaccessibles hypothesis from the preservation theorem and extends it to all **subproper forcing**. This is not another original-question count.
