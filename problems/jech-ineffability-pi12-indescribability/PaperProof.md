# Jech's two-cardinal ineffability implies Baumgartner's Π¹₂-indescribability

**Status updated 30 Dec 2026 · independently reviewed alternative proof of an existing implication, not a newly solved open question.** Later audit located Kamo (1997), Theorem 6.1(1) and Cody–White (2024), Lemma 3.3, which already imply Q9.3 under the source assumptions. See §§6–7 for the prior identity, corrected projection argument and cofinality boundary. No Lean or human peer review is claimed. Proposed answer: yes to Benhamou–Gitman, *Cardinals of the Pκ(λ)-filter games*, Question 9.3, in the arithmetic setting of Sections 2 and 6. Source: [arXiv:2504.00119v2, §9, Q9.3](https://arxiv.org/html/2504.00119v2#S9); [author PDF, Q9.3, p. 36](https://sites.math.rutgers.edu/~tb822/TwoCardinalGames.pdf#page=36). Definitions: [§2, preceding Proposition 2.14](https://arxiv.org/html/2504.00119v2#S2) and [§6, Definition 6.2](https://arxiv.org/html/2504.00119v2#S6). The argument below uses the Jech definition directly.

## 1. Exact setting and claim

Assume ZFC and that κ ≤ λ are regular cardinals with λ^{<κ}=λ, as in §§2, 6 of the source. Write Pκ(λ)={x⊂λ: |x|<κ}; ordinary club means unbounded under inclusion and closed under unions of increasing nonempty sequences of length <κ. Stationary means meeting every such club. Jech's λ-ineffability is the assertion that for every list d=(d_x:x∈Pκ(λ)) with d_x⊆x, there is D⊆λ such that {x:d_x=D∩x} is stationary. The authors' Proposition 2.14 establishes that this implies near λ-supercompactness; their Proposition 2.10, together with the inaccessibility argument of Proposition 2.9, implies that κ is inaccessible. (Equivalently, near λ-supercompactness includes inaccessibility in the source.) In particular κ is uncountable and regular and is a limit cardinal.

For x∈Pκ(λ), put κ_x=|x∩κ|, interpreted as an initial ordinal. Say that x is good if x∩κ=κ_x (as sets of ordinals), exactly the source definition. Let H=V_κ(κ,λ), where V_0(κ,λ)=λ, V_{α+1}(κ,λ)=V_α(κ,λ)∪Pκ(V_α(κ,λ)), and limit stages are unions. Define H_x=V_{κ_x}(κ_x,x) by the corresponding recursion with base x and subsets of size <κ_x. Baumgartner's Π¹₂-λ-indescribability says that if (H,∈,R) satisfies a Π¹₂ sentence φ, for R⊆H, then some good x satisfies (H_x,∈,R∩H_x)⊨φ. The second-order quantifiers here range over the full external powersets of the indicated structures.

**Theorem.** In the above setting, if κ is λ-ineffable in Jech's sense, then it is Π¹₂-λ-indescribable in Baumgartner's sense (source Definition 6.2).

## 2. A fixed-closure refinement of the ineffable branch

We first prove the key lemma. Let F:Pκ(λ)→Pκ(λ) be any *fixed* map. Call x F-closed if, for every y⊆x with |y|<κ_x, F(y)⊆x. A stationary set of points which has this property for one specified F need not be strongly stationary; we will not use such an inference.

**Lemma 1.** For every finite tuple of local lists d^0_x,...,d^{r-1}_x⊆x, there exist D^0,...,D^{r-1}⊆λ and an ordinary stationary S⊆Pκ(λ) such that every x∈S is good with κ_x>ω, is F-closed, and satisfies d^i_x=D^i∩x for every i<r.

*Proof.* For each x not F-closed, choose y_x⊆x satisfying |y_x|<κ_x and F(y_x)⊄x; for F-closed x put y_x=∅. Choose injections t_i:λ→λ, i≤r, with pairwise disjoint ranges, possible as λ is infinite. The set C_tag of x closed under all these unary maps and their partial inverses is an ordinary club: iterating them countably many times enlarges a <κ-sized set to a <κ-sized closed set, and an increasing union of already-closed sets is closed. Interpret partial inverses as total functions using an arbitrary fallback where necessary. The set C_good={x:x∩κ=κ_x>ω} is also an ordinary club. For unboundedness, choose any infinite cardinal δ with ω<δ<κ, strictly above sup(x∩κ), and enlarge x to x∪δ; for closedness, an increasing union of initial cardinals is again an initial cardinal, and the union has size <κ by regularity.

Apply Jech ineffability to the single list

    e_x = x ∩ ( union_{i<r} t_i``d^i_x ∪ t_r``y_x ).

Let E⊆λ be the resulting global set and S_0={x:e_x=E∩x}. Since S_0 is stationary, S_1=S_0∩C_tag∩C_good is stationary. Put D^i=t_i^{-1}[E] for i<r and Y=t_r^{-1}[E]. For x∈S_1, disjointness of the ranges and tag closure imply exactly

    d^i_x=D^i∩x (i<r),   y_x=Y∩x.

Indeed for a∈x, t_i(a)∈x, and the only way t_i(a) belongs to e_x is if a belongs to the corresponding i-th local set; comparing membership in e_x and E gives the equivalence. (Forward tag closure alone is sufficient for this decoding.)

We now exhibit an ordinary club C_Y excluding all non-F-closed members of S_1. There are two cases.

* If |Y|≥κ, fix an injection g:κ→Y and let C_Y consist of x satisfying g``(x∩κ)⊆x. This is a unary-function closure club (extend g to a total map on λ if desired). Then for x∈S_1∩C_Y, |y_x|=|Y∩x|≥|g``(x∩κ)|=κ_x. Such x cannot be non-F-closed, since our selection at non-F-closed x had strict inequality |y_x|<κ_x.
* If |Y|<κ, let C_Y consist of x with Y∪F(Y)⊆x. This is a club by regularity and because Y∪F(Y) has size <κ. For x∈S_1∩C_Y, y_x=Y∩x=Y and F(y_x)⊆x, likewise contradicting the chosen witness at any non-F-closed x.

Thus S=S_1∩C_Y is stationary and has all required properties. □

The lemma remains valid if one requires the original strong-club convention F``P_{κ_x}(x)⊆P_{κ_x}(x), not merely subset of x: choose y_x witnessing either failure, and in the |Y|<κ case additionally require x∩κ to contain some fixed ordinal exceeding |F(Y)| (an ordinary club restriction). Sections 3–4 need only the original form. A prescribed F is chosen before the branch. The extra argument in §7 selects a particular coding map F which lets ordinary club intersections after that choice handle all strong closure tests on the same branch.

## 3. Matching local hierarchies with elementary substructures

By λ^{<κ}=λ, induction over α≤κ gives |V_α(κ,λ)|=λ: at successors there are at most λ^{<κ}=λ new elements, while at limits there are at most κ≤λ stages and each contains the base λ. Fix a bijection b:λ→H. Since κ is regular, H is closed under taking <κ-sized subsets of itself: the hierarchy-stage indices of the elements of any such subset have a common bound <κ, so the subset belongs to a successor stage still below κ. In particular the following is a well-defined map F:Pκ(λ)→Pκ(λ):

    F(y) = {b^{-1}(b``y)} ∪ {b^{-1}(ξ): ξ∈y}.

Here b^{-1}(z) is the unique ordinal code of z∈H; every ordinal ξ<λ is in H and b``y∈H by the closure just proved. The output has size at most |y|+1<κ.

**Lemma 2.** If x is good, κ_x>ω, and x is F-closed for this particular F, then H_x⊆b``x.

*Proof.* Induct on α<κ_x to show V_α(κ_x,x)⊆b``x. For ξ∈x=V_0(κ_x,x), apply F-closure to {ξ}, obtaining b^{-1}(ξ)∈x. For the successor step let Z⊆V_α(κ_x,x) with |Z|<κ_x. By induction y=b^{-1}``Z⊆x and |y|<κ_x. Thus b^{-1}(b``y)=b^{-1}(Z)∈F(y)⊆x and Z∈b``x. The elements already present at the preceding stage are covered as well; limit stages are unions. Since κ_x is an infinite cardinal, it is a limit ordinal and H_x is the union of these stages. □

Next take a sufficiently large regular Θ and the set structure (H_Θ,∈,well-order) with a fixed definable family of finitary Skolem functions. Let N≺(H_Θ,∈,well-order) be any elementary hull containing b,κ,λ,H and the sequence ⟨V_α(κ,λ):α≤κ⟩, and put x=N∩λ. We will only need N of size <κ and x good. The club statement needed in Section 4 is as follows: for any *fixed finite tuple* of additional parameters p in H_Θ, there is a club C_p⊆Pκ(λ) of x such that the Skolem hull N=Sk(x∪{the fixed parameters, p}) has N∩λ=x. To see this, the defining closure operation c(x)=Sk(x∪parameters)∩λ is increasing, idempotent and contains x. It takes <κ-sized x to <κ-sized sets since there are only countably many finitary Skolem functions, and commutes with increasing nonempty unions because each Skolem term uses finitely many arguments. Thus its fixed points are unbounded and closed. We may intersect this club additionally with C_good. The tuple may include A,B,R chosen later; we do not require N to be closed under arbitrary short sequences.

**Lemma 3.** If N is as above and x=N∩λ is good with κ_x>ω, then N∩H=b``x⊆H_x.

*Proof.* Since b is a bijection in N between λ and H, elementary evaluation and elementary inversion give N∩H=b``(N∩λ)=b``x. For a∈N∩H let r(a)=min{α≤κ:a∈V_α(κ,λ)}. This rank is <κ, and r(a)∈N because the hierarchy sequence and a lie in N and the least such α is uniquely definable from them. Hence r(a)∈N∩κ=x∩κ=κ_x. We prove, by induction on r(a)<κ_x, that a∈V_{r(a)}(κ_x,x). If r(a)=0, then a∈λ∩N=x. Nonzero least ranks are successors, say r(a)=α+1. Then a⊆V_α(κ,λ) and |a|<κ. By elementarity there are δ∈N∩κ and e∈N such that e:δ→a is a bijection; this is a genuine bijection in V because H_Θ is transitive and these data are in it. Since δ<κ_x=x∩κ, every ξ<δ is in N. Therefore every member e(ξ) of a lies in N by elementary evaluation, so a⊆N and |a|=δ<κ_x. Each z∈a has r(z)≤α and belongs to N∩H. The inductive hypothesis gives z∈V_{r(z)}(κ_x,x)⊆V_α(κ_x,x). Thus a lies in P_{κ_x}(V_α(κ_x,x)), hence in V_{α+1}(κ_x,x), completing the induction. □

Combining Lemmas 2 and 3, whenever x is both F-closed/good and has the indicated Skolem hull N, we have the literal equality

    H_x=b``x=N∩H.

Moreover, if N contains the finitely many predicates R,A,B ⊆ H (or finite tuples thereof), the structure (H_x,∈,R∩H_x,A∩H_x,B∩H_x) is a first-order elementary substructure of (H,∈,R,A,B). For any first-order existential formula with parameters in N∩H true in the large structure, express its satisfaction by relativizing quantifiers to H and predicates to the corresponding sets, all in H_Θ and N; transitivity of H_Θ makes the relativization absolute. Elementarity supplies a witness in N∩H; Tarski–Vaught applies. No collapse or unauthorized closure property is involved.

## 4. The Π¹₂ reflection proof

Fix R⊆H and a Π¹₂ sentence φ of the form ∀A∃B ψ(A,B), where ψ is first-order in the membership structure expanded by R,A,B. Multiple quantified second-order predicates per block are handled by retaining finite-tuples in Lemma 1 and including their global values as hull parameters; empty blocks can be made nonempty by dummy variables. We may work with unary second-order variables as in the source; the construction also permits finitely many predicate parameters. Assume

    (H,∈,R)⊨∀A∃B ψ(A,B).

Suppose to the contrary that no good x reflects this sentence. For every good x, choose A_x⊆H_x satisfying

    (H_x,∈,R∩H_x,A_x,B')⊨¬ψ(A_x,B')

for every B'⊆H_x. This choice is legitimate in ZFC since the index set Pκ(λ) is a set and each counterexample lies in the external powerset of the corresponding set-sized structure. For all x let d_x⊆x be given by d_x={ξ∈x:b(ξ)∈A_x} at good x and d_x=∅ elsewhere.

Apply Lemma 1 to this list d and the fixed F of Section 3. Obtain D⊆λ and stationary S of good F-closed points with d_x=D∩x. Set A=b``D⊆H. By the assumed truth of φ in (H,∈,R), choose B⊆H such that (H,∈,R,A,B)⊨ψ(A,B). Now choose Θ large enough for all the fixed parameters and A,B,R, and form the ordinary Skolem-closure club C_p from Section 3 for these parameters. As S is ordinarily stationary, pick x∈S∩C_p, and let N be its corresponding hull.

As x belongs to S, Lemma 2 applies; since x is good and comes from the hull N, Lemma 3 applies. Thus H_x=b``x=N∩H. In particular the coded equality d_x=D∩x implies the exact restriction

    A_x=b``d_x=b``(D∩x)=A∩H_x.

(The equality A_x=b``d_x follows precisely because A_x⊆H_x⊆b``x.) Since N contains R,A,B, first-order elementarity of the expanded structures gives

    (H_x,∈,R∩H_x,A_x,B∩H_x)⊨ψ(A_x,B∩H_x).

But B∩H_x is an admissible subset of the local universe H_x, contradicting the defining counterexample A_x. This proves the desired Π¹₂ reflection statement, and answers Q9.3 affirmatively in its stated arithmetic context. □

## 5. Scope and original source check (superseded on priority by §6)

The method also shows the following stronger structural statement without additional hypotheses: for every ordinary-ineffable S⊆Pκ(λ) (every S-list has a coherent ordinary-stationary subset of S), S is Π¹₂-indescribable in Pκ(λ), by running all steps with S as the original domain of the lists. The fixed-map argument in §§1–4 by itself concerns one specified F. The quantifiers for the full ineffability comparison are checked separately in §7. The coding uses λ^{<κ}=λ. Section 7 gives the cofinality range in which this equality follows, and the precise scope of Usuba’s counterexample.

The classical one-cardinal ancestor is Baumgartner's ineffability-implies-Π¹₂ argument, presented e.g. in Cody, *Large cardinal ideals*, [arXiv:2102.09591](https://arxiv.org/abs/2102.09591), Lemma 3.18. Cody §§6.1–6.2 and *Characterizations of the weakly compact ideal on Pκλ* (APAL 171 (2020), no.6, 102791) explain why ordinary and strong stationarity must not be identified in the two-cardinal setting. Our alternative proof uses the fixed-map closure-witness augmentation in Lemma 1, allowing one to use ordinary Jech ineffability without treating every stationary set as strongly stationary. Cody–White, [arXiv:2206.06170](https://arxiv.org/abs/2206.06170), §2.2 Definition 2.1 distinguishes the Jech ordinary-list ineffability operator from the stronger one; their Lemma 3.3 (β=1) attributes the strong-stationary variant to Abe’s Theorem D. As the source itself observes, Yoshihiro Abe's 1998 article, *Combinatorial characterization of Π¹₁-indescribability in Pκλ*, Arch. Math. Logic 37, 261–272, already proves an implication with a stronger ineffability hypothesis; that result is explicitly credited, not presented as novel. Since the present proof answers the weaker Jech version directly, the Abe/Jech equivalence is not assumed.

Original bounded source checks (before locating Kamo's exact prior result; see §6): arXiv:2504.00119v2 and the author's Rutgers manuscript both retain Q9.3; author publication listing names the same article (Israel Journal of Mathematics, to appear in the author's late-2026 CV). Exact title/identifier and question-number searches, queries relating Jech/Abe ineffability to Π¹₂-indescribability and strong stationarity, and the Cody and Usuba prior-literature checks did not locate a matching published answer. The existing root repository was searched previously for corresponding identifiers; no matching document was identified. This remains a bounded novelty check, not a global priority claim. Independent mathematical review and renewed repository/index checks passed on 29 December 2026 before release.

**Updated audit (29 Dec 2026).** The [arXiv record](https://arxiv.org/abs/2504.00119) labels v2 (18 February 2026) the final version, and its HTML §9 continues to pose the question. The [first author's current publication page](https://www.math.tau.ac.il/~tombenhamou/index.html) lists the article as accepted/to appear in Israel J. Math. (2026); the other listed publications and preprints through 2026 do not include a new solution to the implication. The [second author's current research list](https://victoriagitman.github.io/research.html) links the same paper, and her 2025 mini-supercompactness/filter-games research page cites the implication-table setting but does not settle the question. A direct public Hexagon API check (`https://hexagonmath.org/api/v1/works?q=...`) returned zero results for each of `2504.00119`, `ineffability`, `ineffable`, `indescribability`, and `Baumgartner`. Three new GitHub code-search calls on Infinilux/xiaoti-kuangzuo for `2504.00119`, `TwoCardinalGames`, and `Jech ineffability Baumgartner` all returned no results; a repository checkout at 95086bc likewise contains no matching source-identifier or title. Bounded targeted web/arXiv searches with exact author pair, question, Jech/Abe and keywords for 2026 followups yielded the original paper, author's research notes and old related literature rather than a matching downstream answer. All numerical counts refer to those actual searches, not to a proof of unclaimed global novelty.

An independent mathematical audit verified Lemmas 1–3 and the reflection step against the exact source hypotheses. The OpenAlex citation list was rate-limited; the priority check is bounded and does not establish global novelty. For the later check of the equivalence and the role of the arithmetic assumption see §§6–7.


## 6. Prior-art correction: Benhamou–Gitman Q9.3 and its accompanying comparison

The direct fixed-closure proof of Q9.3 can be retained as an alternative argument, but should not be counted as a new mathematical answer: the implication, and indeed the comparison of the two ineffability notions under the paper's arithmetic hypothesis, follow from explicitly published earlier ideal identities and indescribability facts.

### Exact source and prior statements

* Benhamou–Gitman, *Cardinals of the Pκ(λ)-filter games*, arXiv:2504.00119v2, §6 (printed p.21) fixes regular κ≤λ and λ^{<κ}=λ. Definition 6.2 uses Baumgartner's V_κ(κ,λ) hierarchy and good x with x∩κ=|x∩κ|. In §9 (p.36), Q9.3 asks whether Jech's λ-ineffability entails Π¹₂-λ-indescribability, and the paragraph after it mentions Abe's stronger version and the authors' uncertainty about coincidence. Proposition 5.4 already gives winning G₂→Jech λ-ineffability. [Source](https://arxiv.org/pdf/2504.00119v2).
* Shizuo Kamo, *Ineffability and partition property on Pκλ*, **J. Math. Soc. Japan 49 (1997), 125–143**, DOI [10.2969/jmsj/04910125](https://doi.org/10.2969/jmsj/04910125). [Open journal PDF](https://www.jstage.jst.go.jp/article/jmath1948/49/1/49_1_125/_pdf). Visually checked PDF pages 2/13/14/15, printed pages 126/137/138/139 (OCR has a few Greek-letter confusions). Kamo uses Q_x={u⊆x:|u|<|x∩κ|}=P_{κ_x}(x). Definition 3.1, p.126, defines
    NI(I) = {X⊆Pκλ: there is a list s_x⊆x such that ∀S⊆λ, {x∈X:s_x=S∩x}∈I};
    NSI(I) = {X⊆Pκλ: there is a list s_x⊆Q_x such that ∀S⊆Pκλ, {x∈X:s_x=S∩Q_x}∈I}.
  On p.126, S(I) denotes the smallest strongly normal ideal extending I (not the set variable S in the list definitions). Thus NI(NS) is exactly the non-Jech-ineffable ideal, and NSI(S(NS)) is the non-strong-ineffable ideal (coherence over strong subsets and strong-stationary witnesses).
* Kamo Theorem 6.1, p.137, sets θ=λ^{<κ}, p:Pκθ→Pκλ, p(y)=y∩λ. The image ideal f_*(J) is defined on p.125 by f_*(J)={Y:f^{-1}[Y]∈J}. Using 𝒥 and 𝒢 here as local abbreviations for the ordinary and strong iterations, respectively, Theorem 6.1(1) states 𝒢_α(κ,λ)=p_*(𝒥_α(κ,θ)) for α>0. Definition 4.1, pp.128–129, defines 𝒥_0=NS, 𝒥_{α+1}=NI(𝒥_α), 𝒢_0=S(NS), 𝒢_{α+1}=NSI(𝒢_α). In particular
    p_*(NI(NS_{κ,θ})) = NSI(S(NS_{κ,λ})).
  **Projection check.** Lemma 6.4(1), printed p.138, uses ρ_* for ρ(y)=⋃{h(a):a∈y}, with a bijection h:θ→Pκλ. To obtain the projection statement in Theorem 6.1, one uses p=ρ on the club C defined before Lemma 6.3. The earlier assertion that they agree on all of E was false. See §7 for the verification and a counterexample.
* Since the Benhamou–Gitman paper assumes θ=λ^{<κ}=λ, p is the identity. Kamo's α=1 theorem therefore gives the ideal identity
    NI(NS_{κ,λ}) = NSI(S(NS_{κ,λ})).
  This is equality on every X⊆Pκλ, not merely equiconsistency or existence. The hypotheses match the regular uncountable case in the question. More generally, Kamo's theorem compares all positive ordinal iterations, and does not require an extra large cardinal beyond the assumed relevant ineffability. The direct proof in the present repo is an alternative proof of a pre-existing consequence.
* Toshimichi Usuba, *Ineffability of Pκλ for λ with small cofinality*, J. Math. Soc. Japan 60 (2008), 935–954, [PDF](https://www.jstage.jst.go.jp/article/jmath/60/3/60_3_935/_pdf), printed p.938 Fact 2.5(1) and (4), identifies WNS_{κλ} as the smallest strongly normal ideal and, when π:Pκλ→λ is bijective, as NS restricted to {x:π[P_{κ_x}(x)]=x}. Fact 2.8(3) p.939 gives strong normality of NI(NS) when cf λ≥κ. These are related established canonical-coding facts, independently explaining why Kamo's comparison fits the source arithmetic.
* Brent Cody and Philip White, *Two-cardinal ideal operators and indescribability*, Ann. Pure Appl. Logic 175(8) (2024), 103463, [arXiv:2206.06170v5](https://arxiv.org/pdf/2206.06170v5), §2.1–2.2 identifies NSS as the least strongly normal ideal (κ Mahlo), defines strong ≺-lists s_x⊆P_{κ_x}(x), and defines I_≺(I) via their homogeneous sets. For a strongly stationary coherent global trace, homogeneity in their exact sense holds: x≺y implies Q_x⊆Q_y and hence s_x=s_y∩Q_x.
* Cody–White §3.1 states Π¹₀(κ,λ)=NSS_{κλ} (credit Cody, 2020). §3.3 **Lemma 3.3, β=1** states that if every (X,≺)-list has a homogeneous B⊆X in (Π¹₀)^+, then X is Π¹₂-indescribable. The authors explicitly identify this β=1 case with Yoshihiro Abe, *Combinatorial characterization of Π¹₁-indescribability in Pκλ*, Arch. Math. Logic 37 (1998), 261–272, **Theorem D**, DOI [10.1007/s001530050097](https://doi.org/10.1007/s001530050097). The 2024 paper states this implication and refers its base case back to Abe. We have not independently checked the full 1998 text. The prior implication therefore follows from primary, published 1997 and 2024 texts without assuming unverified details of Abe's article.
* The strong-ineffability convention is sometimes phrased via a global trace and sometimes via a ≺-homogeneous strongly stationary family. These agree for present purposes: if a trace exists, homogeneity is immediate. Conversely, a strongly stationary (hence ≺-unbounded) homogeneous H gives a global S=⋃{s_x:x∈H}, and for any x∈H, every y∈H can be simultaneously ≺-extended to z∈H (since |x∪y|<κ, enlarge until κ_z>|x∪y|). Homogeneity gives S∩Q_x=s_x. Thus these variants are not a source of a mismatch.

### Consequences for accounting

If κ is Jech λ-ineffable, the entire Pκλ is NI(NS)-positive. Here κ is Mahlo by §7, so S(NS)=NSS. By Kamo's displayed equality it is NSI(NSS)-positive. By Cody–White Lemma 3.3 with β=1, it is Π¹₂-indescribable in exactly the source hierarchy. Hence Q9.3 was an existing consequence. Likewise the explicitly raised Jech-versus-Abe comparison (in the assumed arithmetic) was an existing full ideal identity, and the conjecture that G₂ implies Abe ineffability follows by combining the source's Proposition 5.4 and that same identity. Do not add either as a new solved question, and remove Q9.3 from the strict new-results count. Its correct independently audited alternative proof is worth retaining, labeled as a direct proof of known implications rather than a new solution. Outside λ^{<κ}=λ this exact inference concerns the projection from θ, and does not assert ordinary λ-ineffability suffices at arbitrary λ.

## 7. Checking the projection and the quantifiers

### The club used in the change of projection

Use [Kamo, pp. 137–139](https://www.jstage.jst.go.jp/article/jmath1948/49/1/49_1_125/_pdf#page=13) with $\kappa$ inaccessible. For the chosen bijection $h:\theta\to P_\kappa\lambda$, set $\pi(x)=h^{-1}[Q_x]$, $D=\{x:2\subseteq x\}$ and $E=\pi[D]$. We have $\rho(\pi(x))=x$ on $D$, since $Q_x$ contains every singleton from $x$. It need not follow that $p(\pi(x))=x$. For instance choose $h(0)=\{\omega\}$ and $x=\omega$. Then $0\notin p(\pi(x))$ although $0\in \rho(\pi(x))$.

On [p. 138 immediately before Lemma 6.3](https://www.jstage.jst.go.jp/article/jmath1948/49/1/49_1_125/_pdf#page=14) Kamo uses the ordinary club

$$
 C=\{y\in P_\kappa\theta:(\forall a\in y)\ h(a)\in Q_{p(y)}
                       \text{ and }p(y)=\rho(y)\}.
$$

To see unboundedness, starting with any small set containing $2$ as a subset, iterate the following enlargements $\omega$ times. For each current $a$ add all members of $h(a)$ and all ordinals below the successor cardinal of $|h(a)|$. For each current $\xi<\lambda$ add the index of $\{\xi\}$. Inaccessibility keeps each stage and the union small. The first instruction gives $\rho(y)\subseteq p(y)$ and the size bounds at the union, and the second gives the reverse inclusion. Increasing unions of fewer than $\kappa$ members of $C$ preserve both inclusions and all the local size bounds. Since the ideal on the source of the pushforward extends NS, $p^{-1}[Z]\mathbin{\triangle}\rho^{-1}[Z]\subseteq P_\kappa\theta\setminus C$ is null for every $Z$. This justifies the projection in Theorem 6.1.

### A direct verification at the first iteration

Here is a check of the implication used from Kamo at $\theta=\lambda$. It also supplies the Mahlo hypothesis in [Cody–White, §2.1](https://arxiv.org/pdf/2206.06170v5#page=3). Let $\kappa$ be regular uncountable, $\lambda\ge\kappa$, and $X\subseteq P_\kappa\lambda$ Jech-positive, meaning that every ordinary list on $X$ has a stationary global trace on $X$. This implies Jech ineffability of the whole space by restriction. In particular $\kappa$ is a strong limit. Otherwise take distinct $t_\delta\subseteq\nu$ for $\delta<\kappa$ and a fixed $\nu<\kappa$. On the ordinary club where $x\cap\kappa$ is an ordinal $\delta>\nu$, use the list $t_\delta$, and put the empty set elsewhere. The club is unbounded by filling an initial segment of $\kappa$, and closed under increasing unions. A stationary trace fixes $t_\delta$ by its restriction to $\nu$ for unboundedly many $\delta$, a contradiction.

Now assume $\lambda^{<\kappa}=\lambda$. Fix a bijection $h:\lambda\to P_\kappa\lambda$. Given **any** list $s_x\subseteq Q_x$ on $X$, code it by $d_x=\{i\in x:h(i)\in s_x\}$. Put $\sigma(y)=\sup(y\cap\kappa)$ and use the single map

$$
 F(y)=\{h^{-1}(y),\ \sigma(y),\ 2^{|\sigma(y)|}\}
        \ \cup\ \bigcup_{i\in y} h(i).
$$

This takes values in $P_\kappa\lambda$ by regularity and the strong limit property. Apply the strengthened form of Lemma 1 on $X$ (all witness choices and the augmented list have domain $X$). We obtain one $D_0\subseteq\lambda$ and an ordinarily stationary $B\subseteq X$ of good $x$ with $\delta=x\cap\kappa=\kappa_x>\omega$, $d_x=D_0\cap x$ and $F[Q_x]\subseteq Q_x$. For every such $x$ we have

$$
 h[x]=Q_x,\qquad s_x=h[D_0]\cap Q_x.
$$

Indeed $h^{-1}(y)\in x$ for $y\in Q_x$, and for $i\in x$, $h(i)\subseteq F(\{i\})\in Q_x$, which gives both inclusion and the strict size bound. The trace equality follows by bijectivity. Also $\delta$ is regular, since a cofinal subset $y$ of $\delta$ of size less than $\delta$ would put $\sigma(y)=\delta$ into $x$. For each $\xi<\delta$, applying $F$ to $\{\xi\}$ puts $2^{|\xi|}$ below $\delta$. Thus every such $\delta$ is inaccessible. For each club $K\subseteq\kappa$, the set of $x$ with $x\cap\kappa\in K$ is an ordinary club by filling initial segments and taking increasing unions. Meeting it with $B$ proves that $\kappa$ is Mahlo.

Finally, **keep $B$ fixed**. Given any $g:P_\kappa\lambda\to P_\kappa\lambda$, intersect $B$ with the ordinary club of sets closed under the unary map $h^{-1}\circ g\circ h$. At every point in this intersection,

$$
 g[Q_x]=g[h[x]]\subseteq h[x]=Q_x.
$$

Consequently $B$ meets every $C_g$ of Cody–White §2.1, hence every weak club. The same global trace has a strongly stationary set of witnesses. In the reverse direction code $d_x\subseteq x$ by the list of singletons $\{\{i\}:i\in d_x\}\cap Q_x$. A global strong trace decodes on the ordinary club $\kappa_x>\omega$ by testing singleton membership, since NSS extends NS for Mahlo $\kappa$. This recovers the comparison on all restrictions in the ineffable case. Applying Cody–White Lemma 3.3 at $\beta=1$ gives Q9.3. Sections 1–4 give a separate proof independent of the citation to Abe for the base case.

### How much cardinal arithmetic is needed?

[Usuba, Theorem 1.2(1) and Proposition 4.1, pp. 941–942](https://www.jstage.jst.go.jp/article/jmath/60/3/60_3_935/_pdf#page=7) proves $\lambda^{<\kappa}=\lambda$ from mild $\lambda$-ineffability and $\operatorname{cf}(\lambda)\ge\kappa$. A stationary exact trace gives a mild one. For each fixed $y\in P_\kappa\lambda$, its points containing $y$ form an unbounded family on which the lists agree with the trace on $y$. Thus for regular uncountable $\kappa$ and **any** $\lambda\ge\kappa$ of cofinality at least $\kappa$, Jech ineffability already gives the coding arithmetic. Regularity of $\lambda$ is unused in the proof once this equality holds.

For the other direction of the boundary, [Usuba, p. 953, following Proposition 6.7](https://www.jstage.jst.go.jp/article/jmath/60/3/60_3_935/_pdf#page=19) gives a specific separation. Under GCH, if there is a least $\kappa$ which is $\kappa^{+\omega}$-ineffable, its $P_\kappa(\kappa^{+\omega})$ fails even $\Pi^1_1$-indescribability. This is an example under the indicated hypotheses. It does not say that every instance of small cofinality fails. All these comparisons use prior results and carry no new-question count.
