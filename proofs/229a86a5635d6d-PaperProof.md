# The ω-club measure survives Henle forcing over ZF + AD

**Independently reviewed complete paper-proof candidate.** This answers both parts of Shimon Garti, *Magidor-like forcing and the cofinality of the Galvin number*, Question 2.4 of [arXiv:2505.12804v1, §2](https://arxiv.org/html/2505.12804v1#S2), published as Questions 10(a),(b), p. 1009 of *C. R. Math.* 363 (2025), 1003–1011 ([DOI 10.5802/crmath.760](https://doi.org/10.5802/crmath.760)). Both answers are affirmative. The ground assumption is ZF+AD, **not** AD+DC, AD⁺, or V=L(R). The extension is not assumed to satisfy AD or DC. No claim is made regarding the distinct Question 3.2 (printed Question 12).

The method is a choice-free localization of the polarized-partition preservation argument of Apter–Henle–Jackson (AHJ), combined with an explicit stem argument. Their published Corollary 5.11, Corollary 9.6 and Proposition 6.4 already give a positive answer in the classical L(R) situation or under the corresponding extra choice hypotheses. Their §5 and §9 are explicitly under DC (and their Prop. 6.4 uses countable closure together with DC). We credit that substantial prior work. The additional work below is removal of that hypothesis when the ambient universe is any model of AD. In particular we must not assume that arbitrary colorings in V are elements of L(R).

## 1. Precise setup and bounded-ordinal agreement

Use [A]^η for subsets of an ordinal set A, with **order type** η, identified with increasing enumerations. All cardinals mentioned before forcing refer to the ground. Put

- W=L(R), a subclass of V;
- ρ=ω₁, κ=ω₂, λ=ω_{ω+1};
- μ=the club measure on ρ.

We use the following classical facts, each in the indicated scope.

1. Kechris's theorem gives W ⊨ ZF+AD+DC. The projective computations and coding-map theorems of Martin, Solovay and Jackson, as recalled in AHJ §2 and the discussion immediately following Def. 5.1, hold in W: δ¹₁=ω₁, δ¹₃=ω_{ω+1}, both are very reasonable strong partition cardinals; their finite pair admits the reasonable block coding of AHJ Def. 5.2 (see the construction in the proof of Prop. 5.7). Also ρ^ρ/μ has ordinal order type κ (Martin–Solovay; AHJ §2 and §11). In W these cardinals are regular and λ<Θ^W, since λ is a projective ordinal strictly below higher projective ordinals.
2. The relevant form of the Moschovakis coding lemma is: if V satisfies AD, B⊆R, and η<Θ^{L(B,R)}, then P(η)^V⊆L(B,R), and a surjection R↠P(η)^V belongs to L(B,R). See Paul Larson, *An Introduction to AD⁺*, Corollary 4.2 ([PDF](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=11)), taking B=∅. Thus for every η<Θ^W, P(η)^V=P(η)^W. (Both directions matter: one follows from the coding lemma, the other from transitivity.)
3. AD implies AC_ω(R), ordinary countable choice for nonempty sets of reals (not dependent choice on R). Because of the surjection in item 2, it also implies countable choice for nonempty subsets of P(λ)^V and finite products thereof: pull back each class of candidates along the surjection and use AC_ω(R).

Consequently all ordinal-valued functions with domain an ordinal ≤λ and range contained in λ belong to W: their graphs can be coded using a fixed pairing of λ×λ with λ in W. The same holds for each finite tuple of such functions, and each countable family of them. In particular W and V have the same cardinals and cofinalities up to λ (compare bijections and cofinal sequences, all coded in P(λ)); the notations ρ,κ,λ agree. Their μ is the same because they have the same P(ρ); all assertions about subsets of ρ and club witnesses are absolute by bounded-ordinal agreement. All ordinal functions ρ→ρ and the equivalence relation modulo μ are the same. The W ordinal collapse identifying ρ^ρ/μ with κ therefore also identifies the full quotient in V. We never use Łoś for an ultrapower of the universe.

## 2. Strong polarized partition property of (ρ,λ) in V, with countably many colors

**Claim.** In V, every coloring c:[ρ]^ρ × [λ]^λ→ω has a monochromatic rectangle [X]^ρ×[Y]^λ with |X|=ρ, |Y|=λ.

We give the proof rather than applying a result requiring DC in V. The underlying binary-game argument is AHJ Prop. 5.3; its coding machinery is used only in W.

### Binary club form

For each i=0,1 let τ₀=ρ and τ₁=λ. By the construction in AHJ Def. 5.2 and Prop. 5.7, fix in W a pair coding map Φ assigning to a real x a pair of partial ordinal functions Φᵢ(x):τᵢ⇀τᵢ (equivalently use their set-valued coding and interpret a coordinate as defined exactly when its value is unique). The finite pair of blocks [0,ρ),[ρ,λ) in their notation is transported to ρ,λ with order-isomorphisms; the finite simultaneous coding follows from Prop. 5.7's countable construction by retaining only the first two blocks. The features needed from those old coding maps are:

- every pair of total functions τᵢ→τᵢ has a code;
- for i<2 and b,d<τᵢ, the set Sᵢ(b,d) of codes that are total on all earlier blocks and have unique values ≤d at all indices ≤b of block i is an old Δᵢ set (AHJ's set S at p. 978);
- if A is an old set in ∃ᴿΔᵢ, all its codes have a defined value at index b of block i, then {Φᵢ(x)(b):x∈A} is bounded in τᵢ, as in AHJ Def. 5.2(5). In particular the continuous image of Sᵢ(b,d), when all its image codes are defined at that index, has this boundedness property.

These facts are used in W only. The coding maps still cover all pairs of total ordinal functions in V by §1, not merely the W ones. Coding relations and their domain statements involve old parameters and the *same* reals and ordinals in both models.

Given an arbitrary binary coloring c:[ρ]^ρ×[λ]^λ→2 in V, extend it to pairs of total functions by giving an arbitrary value, say 0, to pairs that are not strictly increasing. Consider the integer game in V where each player produces a real code x,y. Check the pairs (block,index) lexicographically. At the earliest index where a code is undefined, the player whose code remains defined wins; if both fail at that index, break ties arbitrarily. If both are total, form for each i the function

    Fᵢ(ξ)=sup { max(Φᵢ(x)(b), Φᵢ(y)(b)) : b<ω·(ξ+1) },   ξ<τᵢ.

These values are below τᵢ by regularity. In this case player II wins precisely when the extended c on (F₀,F₁) is 1. Determinacy of this game holds in V even if c is new. Its winning strategy is an integer-game strategy, hence a real (using a fixed coding), so belongs to W. The response to a complete input of the opposing player is a continuous map ψ:R→R also in W, for either winner.

If x∈Sᵢ(b,d), the strategy response ψ(x) must stay valid through this index: otherwise the winning player would be the first to fail. Thus ψ[Sᵢ(b,d)] consists of codes defined in block i at b. This implication, although inferred from the winning property in V, is a statement about the same codes in W. Define in W

    gᵢ(b,d)=sup{ Φᵢ(ψ(x))(b)+1 : x∈Sᵢ(b,d) }.

The boundedness clause gives gᵢ(b,d)<τᵢ. Let Eᵢ be the ordinary club in τᵢ consisting of closure points of gᵢ (i.e. for α∈Eᵢ and b,d<α, gᵢ(b,d)<α). One may discard an initial segment. Regularity makes Eᵢ closed and unbounded: iterating sup bounds on all pairs below a given ordinal countably many times gives arbitrarily high closure points. All these constructions belong to W.

Say an increasing τᵢ-sequence F is good if each entry has cofinality ω, the sequence is uniformly supplied with cofinal ω-sequences, F(ξ)>sup_{η<ξ}F(η), and F(ξ)>ω·(ξ+1). Consider two good functions Fᵢ whose ranges are subsets of the limit points of Eᵢ. Each Fᵢ (together with its uniform witnesses) is in W by §1. Construct increasing hᵢ:τᵢ→Eᵢ by filling each block of ω indices ω·ξ+n (n<ω) with a strictly increasing Eᵢ-sequence approaching Fᵢ(ξ), above all earlier Fᵢ entries and above the index of every element in that block. This is possible since Fᵢ(ξ) is a limit point of Eᵢ of cofinality ω, strictly exceeds both relevant bounds, and the uniform cofinal witnesses allow deterministic recursive least choices. Then

    sup_{b<ω·(ξ+1)} hᵢ(b)=Fᵢ(ξ),  hᵢ(b)≥b.

Choose a real x coding (h₀,h₁), and let the winner respond using ψ. All response functions are total. Since hᵢ is increasing, x∈Sᵢ(b,hᵢ(b)); and since hᵢ(b+1)∈Eᵢ exceeds b and hᵢ(b),

    Φᵢ(ψ(x))(b)<hᵢ(b+1).

At each ordinal ω·(ξ+1), every successor b+1 of an earlier b remains earlier, since it is a limit ordinal. Hence the game functions formed by cumulative suprema of maxima are exactly (F₀,F₁). They have the color of the winner (0 for I, 1 for II). This proves binary homogenization on good functions into the limit points of two ordinary clubs in V, without choice for the new coloring.

### Countably many colors

For an ω-valued coloring apply the binary argument to each of the tests c=n. Choose pairs of witnessing clubs for the tests using precisely AC_ω(P(λ)) from §1; these are independent simultaneous choices, not a dependent-choice construction. For i=0,1 intersect the clubs and take the limit points to obtain an ordinary club Eᵢ*. This intersection is unbounded by the canonical least-ordinal construction cycling through the countable clubs at each countable stage and taking its supremum; closedness is immediate. The two clubs and their entire countable sequence are old ordinal data by §1.

From each Eᵢ* construct by ordinal recursion a sequence Dᵢ of length τᵢ of points with cofinality ω, uniformly supplied by ω-sequences, such that the point at position ξ exceeds the supremum of all earlier points and ω·(ξ+1). For example, above these bounds take the supremum of the next strictly increasing ω points of Eᵢ*. Every subsequence of order type τᵢ has the good-function properties; at a new index ξ its original index is at least ξ, so the growth bound persists. For every pair of these subsequences each test c=n has the same value, hence c is constant. This proves the claim with X=D₀,Y=D₁. As usual it can also be restricted to any full-sized subrectangle by using increasing enumerations of the two sets.

## 3. From (ρ,λ) to the mixed countable partition property of (κ,λ)

The needed mixed property is, for *each fixed countable β*, and every sequence of colorings

    d_α:[κ]^α × [λ]^β → 2,   α<ρ,

there exist B∈[κ]^κ,D∈[λ]^λ such that each d_α is constant on [B]^α×[D]^β (the colors can depend on α).

For p∈[ρ]^ρ put

    S(p)={ [q]_μ : q∈[p]^ρ } ⊆ κ.

Here [q]_μ denotes the ordinal class of the increasing function q in the ordinal quotient ρ^ρ/μ. We use two concrete properties of Kleinberg's break/shuffle construction, quoted in AHJ Fact 9.3 and the proof of Prop. 9.2, pp. 997–998:

- S(p) has order type κ. It is unbounded because given any representative f:ρ→ρ one can construct an increasing q with values in p pointwise exceeding f; κ is regular in W and V.
- If z∈[S(p)]^α, α<ρ, there is p'∈[p]^ρ such that the first α entries of S(p') are exactly z. This is the image-surjectivity assertion of the break/shuffle maps in the proof of AHJ Prop. 9.2: select representatives of the α entries of z from [p]^ρ, and shuffle them to a member of [p]^ρ whose first α break-classes are those entries. It applies with a single measure, so no multiple-measure issue arises. These statements and their witnesses are used in W only: p, z, and all potential representatives are ordinal data below λ, and are therefore in W. Countable choice and the break/shuffle maps are available there.

Also S(p) is unchanged when an initial segment of p of countable length is removed. For q∈[p]^ρ, delete its own countable initial segment until it lies in the given tail. The original and trimmed increasing enumerations agree on a club in ρ: for any countable cut ξ, ξ+η=η at club many η<ρ. They represent the same class modulo μ. The reverse inclusion follows from subset inclusion.

For each α<ρ define a binary coloring on full-sized pairs

    e_α(p,q) = d_α(S(p)↾α, q↾β),
                  p∈[ρ]^ρ, q∈[λ]^λ.

The notation ↾α means the initial α entries. In particular e_0 is legitimate. Each e_α is insensitive to deleting an initial segment of p. We will homogenize the entire ρ-indexed family simultaneously without assuming a ρ-color partition relation at ρ (which would be false in general).

Define H(p,q) to be the least α<ρ for which e_α is nonconstant on [p]^ρ×[q]^λ, and ρ if no such α exists. Since each e_α is invariant under trimming p, H itself has this invariance: every full-sized sub-sequence of p can be trimmed into a given tail without changing its e_α values. Apply the binary full-sized polarized property from §2 to the test H(p,q)<min(p). Let X,Y be homogeneous.

If the test is false, H(p,q)=ρ throughout the rectangle: an ordinal H(p,q)<ρ could be made smaller than the new minimum by trimming p, contrary to homogeneity. Thus all e_α are constant on [X]^ρ×[Y]^λ.

If the test is true, put ξ=min X. Prepending ξ to p (and omitting a repetition if necessary) leaves H unchanged, so H(p,q)<ξ for every (p,q) in the rectangle. If ξ=0 this is already impossible; otherwise ξ is countable. Fix an injection ξ→ω and apply the countably-colored full-sized polarized property from §2 within the rectangle. We obtain X',Y' on which H is a constant α*<ρ. But e_{α*} is binary, so a further full-sized subrectangle X'',Y'' is homogeneous for it. Constancy of H on the larger rectangle says H(X'',Y'')=α*, contradicting the definition. Hence the true-test case is impossible.

We have found X,Y simultaneously homogeneous for all e_α. Set B=S(X),D=Y. For any z∈[B]^α, take p∈[X]^ρ whose S(p) starts with z, using the break/shuffle property. For any v∈[Y]^β, extend v to q∈[Y]^λ with first β entries v, by adding a tail after sup(v). Then d_α(z,v)=e_α(p,q), the common color. This proves the mixed partition property. The same conclusion holds inside any A∈[κ]^κ by pulling d_α back along the increasing enumeration κ→A (and similarly in the other coordinate). In particular κ→(κ)^{<ρ}_2 follows, by colorings independent of their second coordinate.

## 4. Henle forcing facts and the new no-countable-ordinal-sequences argument

Let P=M_{ρ,κ}, exactly Garti's Definition 1.4 (printed Def. 5). A condition is (s,A) with s∈[κ]^{<ρ}, A∈[κ]^κ, sup s<min A. In the stronger order, stems grow by appending the ω-block suprema of a countable subset of the old A, and the allowed tail family ⟨A⟩ shrinks. More precisely see Garti's definition or the identical AHJ Def. 3.1: the relation s⊆s' there does yield **end-extension**, because all appended ordinals are above sup s. Denote the omega-block-supremum operation on an increasing t by ωt, in the notation of AHJ. The following combinatorial facts are used.

- Henle's Prikry property gives a deciding extension with the **same stem** for any forcing sentence and condition. Henle proves this under κ→(κ)^{<ρ}, which was shown in §3; the same applies to his theorem that no new bounded subsets of κ are added. See AHJ §3, Facts 3.2–3.3, citing Henle [1983] Prop. 1.1 and 1.3. AHJ explicitly state that the hypotheses of §3 here do not require AD+DC. In particular ρ=ω₁ stays regular and all cardinals ≤κ stay cardinals.
- Any two conditions of P with the same stem are compatible (AHJ after Def. 3.1). Given compatible conditions whose stems are comparable, a common extension with the longer of those stems exists: use a common stronger condition's tail. The longer stem is an allowed extension of the shorter one because it is an initial segment of the stronger stem; an initial segment of a sequence of successive ω-block suprema of t is the sequence of block suprema of the corresponding initial segment of t. The common tail from the stronger condition lies above both stems and its allowed tail family is contained in both old tail families. These are purely ordinal operations.
- Conditions with arbitrarily prescribed countable lower bounds on stem lengths are dense. From an unbounded A, choose an initial ω·η tuple above the old stem, for countable η of sufficiently large order type, append its successive block suprema, and take an unbounded tail of A above the new stem. Thus generic stems form a chain under end-extension of unbounded lengths in ρ.
- Garti identifies Henle forcing here as preserving cardinals (after Def. 1.4). For an independent source of that cardinal-preservation assertion in this precise case, use the proof of AHJ Prop. 9.8 with its smaller κ there equal to our ρ, and its ultrapower equal to our κ. Its proof applies to our ambient V: the ordinary strong partition relation at ρ was shown in §2, and the quotient ρ^ρ/μ=κ has been identified in §1. The noncollapse argument uses the arbitrary forcing name to define its ground ordinal coloring and applies the ambient strong partition assertion; this does not assume that the name or the coloring is old in W. The only countable representative-selection in that proof (p. 1000, choosing v_α from [q]^ρ for α<ξ<ρ, representing a given countable s⊆S(q)) is a problem involving solely bounded-ordinal data q,s, all in W, so may be carried out in W with DC, and its break/shuffle identities hold in V by §1. The remaining steps are comparisons of ordinal colors and explicit ordinal recursions; two sequential applications of the strong partition relation are finite choices in V. Thus all ground cardinals are preserved, in particular λ is still ω_{ω+1}.

We need more than the no-new-bounded-subsets theorem at κ. In this model of AD we cannot simply invoke countable closure plus DC, because full DC need not hold in V. Instead the following special argument deals directly with ordinal sequences.

**Claim.** In every generic extension V[G] by P, every function f:ν→Ord, ν<ρ, belongs to V.

Fix a name ḟ and p∈G forcing that it is such a function on ν (ν is a ground ordinal). For each i<ν let ℓ_i be the least stem length of a condition in G extending p and deciding ḟ(i) as an ordinal. The forcing theorem gives existence; this is a minimum of a set of ordinals, so the sequence of least lengths exists without any choice in the extension. As ρ=ω₁ remains regular, choose in G a condition q extending p with stem r of length strictly larger than sup_i ℓ_i. This is possible by the density above. For any i, there is (separately, without selecting a sequence of conditions) a condition p_i∈G of length ℓ_i deciding ḟ(i)=a_i. The stems of q and p_i are comparable, with r longer. Hence there is a common extension with stem exactly r, deciding this value. The common-extension property above proves existence in V, and all conditions with stem r are mutually compatible, so the value of ḟ(i) among such deciding conditions is unique. Consequently f is the function in V given by assigning to i the unique ordinal forced for ḟ(i) by some condition with stem r extending p. Its definition is by Replacement on ν, using only the two ground parameters r and ḟ and the ground forcing relation, and agrees with f(i) for every i. This proves the claim. In particular all countable sequences of ordinals below λ, and [λ]^{ω+ω}, are unchanged. No dependent-choice principle has been invoked in V or V[G].

## 5. Preservation of the upper countable partition relation

Let β=ω+ω (the proof works for any fixed countable β). Work with an arbitrary P-name ċ and p=(s,A) forcing ċ:[λ]^β→2. By §4 the domain consists of the same subsets of λ in V and V[G]. For t∈[A]^{<ρ}, u∈[λ]^β, in V assign d(t,u) the unique bit forced for ċ(u) by some extension of p with stem s appended with ωt. Such a stem is legitimate, since A above s and t is countable, and can first be given a tail of A above it. The Prikry property gives a deciding condition with this stem; uniqueness follows from same-stem compatibility. There is no selection of tails in the definition, merely a uniquely determined bit.

Apply the mixed partition property from §3 separately by stem length, but simultaneously for all lengths: take B⊆A unbounded in κ and D∈[λ]^λ such that for every α<ρ, d is constant on [B]^α×[D]^β. Set p'=(s,B), a valid extension. We claim that p' forces ċ to be constant on [D]^β. If not, using the ground domain and the forcing theorem there would be r≤p' and actual ground u,v∈[D]^β with r forcing ċ(u)=0 and ċ(v)=1. The r-stem is s appended with ωt for some t∈[B]^{<ρ}, by the defining order. Then d(t,u)=0 and d(t,v)=1, contrary to homogeneity for α=otp(t). Notice we only need to compare two values decided by **one** condition, so no alignment of independently chosen stem lengths is needed.

The set of such p' is dense for any ċ. Therefore in V[G], λ→(λ)^{ω+ω}_2. This even shows that homogeneous sets D may be taken from the ground. We have used AD only in the original universe. In V[G] cardinal λ is regular: if it were singular, take a cofinal sequence of length cf(λ)<λ and color pairs by whether they are in the same bounded interval of that sequence; neither color can support a λ-sized homogeneous subset. This contradicts the pair partition relation, implied by λ→(λ)^{ω+ω}_2 by taking the first two entries.

## 6. Extracting the normal measure in ZF

For completeness we give the ordinary Kleinberg argument rather than relying on any form of choice in V[G]. A subset C of λ is an ω-club if unbounded and closed under suprema of increasing ω-sequences. Let U be the filter of all sets containing an ω-club (this is what is meant by the ω-closed-unbounded ultrafilter in Garti's question). Regularity and λ→(λ)^{ω+ω}_2 suffice.

For an unbounded B⊆λ let Lim_ω(B) be the suprema of strictly increasing ω-sequences in B. It is unbounded and ω-closed by taking least successive B-elements approaching the supremum of an increasing sequence of such limits; no choice of countably many arbitrary witnesses is needed. For any X⊆λ color [λ]^ω by membership of its supremum in X. A homogeneous B makes Lim_ω(B) contained in X or its complement. Two ω-clubs have nonempty intersection (indeed unbounded intersection) by alternately taking least larger points and then their countable supremum. Thus U is a proper nonprincipal ultrafilter.

For any γ<λ, λ→(λ)^{ω+ω}_2 implies λ→(λ)^ω_{2^γ}, where 2^γ here is the set of binary functions on γ, possibly non-well-orderable. To see this, for F:[λ]^ω→2^γ color an (ω+ω)-sequence by whether the F colors of its two successive ω-blocks agree. If homogeneous equal, any two ω-subsets of the homogeneous set acquire the same color by comparing both to a later ω-block. If homogeneous unequal, the successive λ disjoint ω-blocks give an injection λ→2^γ. This is impossible: λ→(λ)^4_2 implies λ→(λ)^2_γ (apply the same equality test to ordered disjoint pairs; the unequal case injects λ into γ). An injection λ→2^γ would color its pairs by the least coordinate of difference, and homogeneity for this γ-valued coloring is impossible on three distinct elements. All block concatenations exist because λ is a regular uncountable initial ordinal. The finite-exponent binary properties are restrictions of the original partition relation.

Given any sequence (X_ξ:ξ<γ) from U, γ<λ, color an ω-subset a by the vector of membership of sup(a) in the X_ξ. A full-sized homogeneous B for this vector exists by the preceding paragraph. Each bit must be positive: otherwise Lim_ω(B) would be an ω-club disjoint from X_ξ, which contains an ω-club. Hence Lim_ω(B)⊆⋂_{ξ<γ}X_ξ. This proves λ-completeness without choosing an ω-club for each X_ξ simultaneously.

Finally, let f:Z→λ be regressive on some Z∈U (discard 0). Fix an ω-club A⊆Z. Color [A]^ω by the test f(sup(a))≤min(a). A full-sized homogeneous B⊆A must have true test: otherwise take any ω-subset a of B and delete finitely many initial entries, enough that its new minimum is above the regressive value at its unchanged supremum. For every η∈Lim_ω(B) one may prepend min(B) to an ω-sequence giving η (with repetitions removed), still an ω-sequence, so f(η)≤min(B). Thus on Lim_ω(B) the range of f is bounded below λ. By λ-completeness and ultraﬁlterness, one fiber of f on this set lies in U; otherwise the fewer than λ complements of its possible fibers would have intersection disjoint from a member of U. This gives normality. Equivalently U is closed under diagonal intersections, by the standard regressive-function characterization (take least failed index if a diagonal intersection were not measured).

We have proved in V[G] that λ=ω_{ω+1} carries the normal λ-complete ultrafilter generated by its ω-closed unbounded sets. This affirms both original subquestions, with the weaker AD-only ground hypothesis. □

## References and novelty boundaries

- Garti source: [arXiv:2505.12804v1, Question 2.4](https://arxiv.org/html/2505.12804v1#S2), and [published article, pp. 1003–1011](https://doi.org/10.5802/crmath.760), printed Questions 10(a),(b), p. 1009.
- A. Apter, J. Henle, S. Jackson, *The calculus of partition sequences, changing cofinalities, and a question of Woodin*, Trans. AMS 352 (2000), 969–1003, [DOI](https://doi.org/10.1090/S0002-9947-99-02554-4), [author-posted full text](https://www.researchgate.net/publication/344659772_The_calculus_of_partition_sequences_changing_cofinalities_and_a_question_of_Woodin), §2, Def. 3.1, Facts 3.2–3.3, Def. 5.2, Props. 5.3 and 5.7, Cor. 5.11, Prop. 6.4, Fact 9.3 and proof of Prop. 9.2, Cor. 9.6, Prop. 9.8. The old AD+DC chain of implications is not new; the present proof localizes those ingredients to remove DC from the ambient ground/extension.
- J. Henle, *Magidor-like and radin-like forcing*, Ann. Pure Appl. Logic 25 (1983), 59–72, [DOI](https://doi.org/10.1016/0168-0072(83)90054-4), Props. 1.1, 1.3, 1.5 (also restated in AHJ §3).
- P. Larson, *An introduction to AD⁺*, [Cor. 4.2 and Thm. 5.1](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=11): Moschovakis bounded-ordinal sharing theorem and Kechris's DC theorem in L(R).
- E. Kleinberg, *Strong partition properties for infinite cardinals*, JSL 35 (1970), 410–428, and *Infinitary Combinatorics and the Axiom of Determinateness*, LNM 612 (1977), the classical normal ω-club measure consequence of the partition property; a detailed pedagogical formulation is A. Caicedo, [partition calculus, Theorem 10](https://caicedoteaching.wordpress.com/wp-content/uploads/2009/04/580-partition21.pdf#page=6).

Prior search: actual source and published numbering confirmed, searched exact paper title + question number + measurability/polarized partition/Henle with Garti/Apter/Jackson, found the substantial older DC-preservation chain but not a published AD-only resolution or a matching independent complete proof. Searched user's xiaoti-kuangzuo main for arXiv ID 2505.12804 with no result; searched web for exact paper/title + site:worldresearchstate.com, hexagonmath.org, openmaths.org, github.com, ademb10.com; no matched proposed answer appeared. The precise AD-only extension passed independent mathematical audit, not a global priority claim. Importance 4.5/5: genuine choiceless measurability preservation under singularizing forcing; two linked original subquestions, not two unrelated discoveries.

Independent mathematical audit: checked Larson Corollary 4.2, AHJ §§3,5,9 (including Fact 9.3, Proposition 9.2 and Proposition 9.8), the ground-only countable representative choices and the no-new-countable-ordinal-sequence argument, the exact source question and the ZF extraction of the normal measure. No Lean verification or external peer review is claimed.

Independent prior check: the published 2025 article still asks both Questions 10(a),(b) in an AD (not AD+DC) ground. Four direct Hexagon API queries (2505.12804, Garti Henle measurability, Magidor-like forcing, omega-club measure AD) returned zero matching results in the independent audit. Related Apter–Jackson–Löwe 2013 results for some cardinals are distinct; AHJ 2000 already covers the DC case. A separate repeat API attempt was forbidden, so no exhaustive citation audit is claimed. The new contribution is precisely the ambient AD-only localization.
