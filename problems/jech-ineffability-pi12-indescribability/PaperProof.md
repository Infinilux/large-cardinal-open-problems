# Jech's two-cardinal ineffability implies Baumgartner's Π¹₂-indescribability

**Candidate complete paper proof, independently mathematically reviewed; not Lean-verified or externally peer-reviewed.** Proposed answer: yes to Benhamou–Gitman, *Cardinals of the Pκ(λ)-filter games*, Question 9.3, in the arithmetic setting of Sections 2 and 6. Source: [arXiv:2504.00119v2, §9, Q9.3](https://arxiv.org/html/2504.00119v2#S9); [author PDF, Q9.3, p. 36](https://sites.math.rutgers.edu/~tb822/TwoCardinalGames.pdf#page=36). Definitions: [§2, preceding Proposition 2.14](https://arxiv.org/html/2504.00119v2#S2) and [§6, Definition 6.2](https://arxiv.org/html/2504.00119v2#S6). Proposed importance 4.5/5: fills a missing arrow in a recent two-cardinal large-cardinal comparison diagram, using the weaker Jech definition rather than the stronger Abe variant.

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

The lemma remains valid if one requires the original strong-club convention F``P_{κ_x}(x)⊆P_{κ_x}(x), not merely subset of x: choose y_x witnessing either failure, and in the |Y|<κ case additionally require x∩κ to contain some fixed ordinal exceeding |F(Y)| (an ordinary club restriction). This strengthened formulation is not needed below. Crucially, F is fixed before the ineffable branch is selected; afterwards ordinary club intersections may depend on the global branch. There is no assertion of a single branch that meets every strong closure club.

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

## 5. Scope and source/novelty check

The method also shows the following stronger structural statement without additional hypotheses: for every ordinary-ineffable S⊆Pκ(λ) (every S-list has a coherent ordinary-stationary subset of S), S is Π¹₂-indescribable in Pκ(λ), by running all steps with S as the original domain of the lists. This is a strengthening about the underlying ideals, not a new numbered-question count. Even the original theorem does *not* establish that Jech's and Abe's full ineffability notions coincide: the strong-club closure refinement of Lemma 1 has the quantifier order “for each specified F there is a coherent branch”, not “there is a branch meeting every F.” No claim about G_2 winning strategies or stronger indescribability levels is made. The cardinal-arithmetic hypothesis λ^{<κ}=λ is indispensable for our particular λ-sized coding; we make no claim outside the source's §§2,6 hypotheses. In particular, Toshimichi Usuba, *Ineffability of Pκλ for λ with small cofinality*, J. Math. Soc. Japan 60(3) (2008), 935–954, [DOI 10.2969/jmsj/06030935](https://doi.org/10.2969/jmsj/06030935), proves a separation of even Π¹₁-indescribability from ineffability when λ^{<κ}=2^λ, outside the setting here.

The classical one-cardinal ancestor is Baumgartner's ineffability-implies-Π¹₂ argument, presented e.g. in Cody, *Large cardinal ideals*, [arXiv:2102.09591](https://arxiv.org/abs/2102.09591), Lemma 3.18. Cody §§6.1–6.2 and *Characterizations of the weakly compact ideal on Pκλ* (APAL 171 (2020), no.6, 102791) explain why ordinary and strong stationarity must not be identified in the two-cardinal setting. Our new step is the fixed-map closure-witness augmentation in Lemma 1, allowing one to use ordinary Jech ineffability without treating every stationary set as strongly stationary. Cody–White, [arXiv:2206.06170](https://arxiv.org/abs/2206.06170), §2.2 Definition 2.1 distinguishes the Jech ordinary-list ineffability operator from the stronger one; their Lemma 3.3 (β=1) attributes the strong-stationary variant to Abe’s Theorem D. As the source itself observes, Yoshihiro Abe's 1998 article, *Combinatorial characterization of Π¹₁-indescribability in Pκλ*, Arch. Math. Logic 37, 261–272, already proves an implication with a stronger ineffability hypothesis; that result is explicitly credited, not presented as novel. Since the present proof answers the weaker Jech version directly, the Abe/Jech equivalence is not assumed.

Current source checks: arXiv:2504.00119v2 and the author's Rutgers manuscript both retain Q9.3; author publication listing names the same article (Israel Journal of Mathematics, to appear in the author's late-2026 CV). Exact title/identifier and question-number searches, queries relating Jech/Abe ineffability to Π¹₂-indescribability and strong stationarity, and the Cody and Usuba prior-literature checks did not locate a matching published answer. The existing root repository was searched previously for corresponding identifiers; no matching document was identified. This remains a bounded novelty check, not a global priority claim. Independent mathematical review and renewed repository/index checks passed on 29 December 2026 before release.

**Updated audit (29 Dec 2026).** The [arXiv record](https://arxiv.org/abs/2504.00119) labels v2 (18 February 2026) the final version, and its HTML §9 continues to pose the question. The [first author's current publication page](https://www.math.tau.ac.il/~tombenhamou/index.html) lists the article as accepted/to appear in Israel J. Math. (2026); the other listed publications and preprints through 2026 do not include a new solution to the implication. The [second author's current research list](https://victoriagitman.github.io/research.html) links the same paper, and her 2025 mini-supercompactness/filter-games research page cites the implication-table setting but does not settle the question. A direct public Hexagon API check (`https://hexagonmath.org/api/v1/works?q=...`) returned zero results for each of `2504.00119`, `ineffability`, `ineffable`, `indescribability`, and `Baumgartner`. Three new GitHub code-search calls on Infinilux/xiaoti-kuangzuo for `2504.00119`, `TwoCardinalGames`, and `Jech ineffability Baumgartner` all returned no results; a repository checkout at 95086bc likewise contains no matching source-identifier or title. Bounded targeted web/arXiv searches with exact author pair, question, Jech/Abe and keywords for 2026 followups yielded the original paper, author's research notes and old related literature rather than a matching downstream answer. All numerical counts refer to those actual searches, not to a proof of unclaimed global novelty.

An independent mathematical audit verified Lemmas 1–3 and the reflection step against the exact source hypotheses. The OpenAlex citation list was rate-limited; the priority check is bounded and does not establish global novelty. The result is not a claim to settle the equivalence of Jech and Abe ineffability or any case outside the stated arithmetic hypotheses.
