# A countermodel for the strengthened parameter clause of Dimonte–Iannella–Lücke Question 5.1

**Scope.** This is a relative-consistency negative answer to the **second, stronger parameter clause** of Question 5.1 of Vincenzo Dimonte, Martina Iannella and Philipp Lücke, *Descriptive properties of I2-embeddings*, Journal of Symbolic Logic 91(3) (2026), pp.951–976, [DOI 10.1017/jsl.2024.75](https://doi.org/10.1017/jsl.2024.75), §5; arXiv:2311.00376v3 (4 November 2024), p.20, [source](https://arxiv.org/pdf/2311.00376v3#page=20). The published §5 has the same Question 5.1 and both parameter clauses. The question assumes a strictly increasing sequence λ⃗ of <λ-supercompact cardinals cofinal in λ, and first asks for the perfect set property for Σ1 definitions from parameters in V_λ ∪ {λ⃗}. Its expressly proposed strengthening allows V_λ itself as an additional parameter. We refute that strengthening, without deciding the first clause or Question 5.2.

**Theorem.** Suppose W satisfies ZFC, V=HOD and there is a proper class of supercompact cardinals. There is an inner model M of W satisfying ZFC, a strictly increasing sequence λ⃗ = <λ_n : n<ω> of cardinals with supremum λ, and X ⊆ P(λ), such that, in M:

1. every λ_n is <λ-supercompact;
2. |X| = λ^+;
3. X is Σ1-definable from just V_λ and λ⃗;
4. there is no continuous injection from ^ωλ into X, with exactly the topologies used in the source.

In particular, no perfect embedding as in the strengthened clause exists. For an explicit consistency hypothesis for W, Apter–Gitman–Hamkins, *Inner models with large cardinal features usually obtained by forcing*, [Theorem 30(3), p.22](https://arxiv.org/pdf/1111.0856#page=22), proves the existence of such an inner model W (also satisfying the Ground Axiom) from a weakly iterable limit δ of <δ-supercompact cardinals. We claim this sufficient upper bound, **not** a minimum consistency strength.

The proof uses the authors' own thin wellorder-code mechanism (Theorem 2.3, pp.5–6). The additional step is to code the entire relativized constructibility parameter into the choice of supercompact cardinals, using the allowed parameter V_λ to decode it.

## 1. Choosing the rank and fixing the canonical bounded enumerations

Work initially in W. Let F:Ord → Ord be the increasing class enumeration of the supercompact cardinals. For each x let b(x) be the least ordinal β such that x belongs to V_β and is uniquely definable in (V_β,∈) by a first-order formula with finitely many ordinal parameters below β. Such an ordinal exists: V=HOD implies x is ordinal-definable in W, and ordinary finite-formula reflection supplies a sufficiently high V_β in which the definition uniquely identifies x. The function b is first-order definable by the uniform satisfaction relation for set structures, not by a truth predicate for W.

Choose a strictly increasing sequence <δ_n:n<ω> of supercompact cardinals in W, with δ_0>ω, such that

    δ_(n+1) > F(δ_n)
    δ_(n+1) > sup{b(x)+1 : x ∈ V_{δ_n}}.

The indicated supremum is a set ordinal by Replacement, and the supercompact cardinals are unbounded. Put λ = sup_n δ_n. Then λ is a singular strong-limit cardinal of cofinality ω and is a limit of inaccessible cardinals. Moreover,

    F[λ] ⊆ λ, and
    for all x ∈ V_λ, b(x)<λ.                               (1)

The first assertion gives λ-many supercompact cardinals below λ. We require this closure point property, not that the singular λ is itself supercompact.

Let A=V_λ^W. By (1), A carries a canonical wellorder computed solely from its membership structure. To define it, code a potential definition by (β,m,ξ⃗), where β<λ, m is a natural-number code of a formula with the specified finite number of ordinal parameters, and ξ⃗ is a tuple of ordinals below β of that length. Order these codes first by β, then by m, then lexicographically by the tuple (for each fixed formula code the tuple length is fixed). This is a wellorder. Assign to each x∈A the least code whose formula uniquely defines x in V_β, and order the elements of A by their assigned codes. Denote this wellorder by <_A. Distinct x cannot share such a code, and (1) ensures every x has a code.

This is a uniform first-order definition **over the set structure A**. Indeed A contains all V_β for β<λ, the bounded hierarchy witnessing each of them, and the satisfaction relation (and the finite formula coding machinery) for each such V_β. Every such hierarchy or satisfaction table lies below the next sufficiently large inaccessible cardinal below λ: its constituent elements have rank bounded by β+ω together with finitely many coding operations. The two assertions that a code gives a unique definition and that no smaller code does so are therefore evaluated correctly in A. There is no assertion here that A is elementary in W.

For α<λ let e_α:η_α → P(α) be the increasing enumeration of P(α) under <_A. Its domain is the **ordinal order type** η_α (not necessarily an initial ordinal). Since λ is a strong limit, 0<η_α<λ. Both the enumeration and its domain are uniquely determined by A and α. All subsets of α occur in A.

## 2. A constructible inner model retaining the whole rank

The set A has cardinality λ in W. Indeed every rank V_α below λ has cardinality <λ, as witnessed by a larger inaccessible cardinal below λ, and A contains all ordinals below λ. Use a bijection λ→A to code the membership relation on A into z⊆λ. Also encode the graph of the cofinal sequence <δ_n:n<ω> into the same z by disjoint tags and the standard ordinal pairing on the infinite initial ordinal λ. For clarity, the pairing can be obtained by wellordering ordinal pairs first by the maximum coordinate and then lexicographically; for every infinite initial ordinal λ the order type of the restricted order is λ, and the pairing graph is definable by its order-type calculation. All this is definable from λ and absolute between the models in question.

Let M=L[z]. In W the coded relation is wellfounded and extensional, hence it is so in M. M's Mostowski collapse is the actual A, by uniqueness and transitivity of the collapse. Thus A∈M and V_λ^M=A=V_λ^W. The sequence <δ_n:n<ω> also belongs to M. Since λ was a cardinal in W, it remains one in M. In particular λ still has cofinality ω, and the agreement of the bounded power sets and the rank implies it remains a strong-limit limit of inaccessible cardinals.

From now on work in M unless stated otherwise. Let S be the increasing enumeration of all κ<λ that are <λ-supercompact. This property is determined by A, via the usual normal fine κ-complete ultrafilter characterization on P_κ(θ), for every ordinal θ with κ≤θ<λ. For each fixed θ<λ all the subsets of P_κ(θ), the measure, the functions for normality, and the sequences of length <κ needed for completeness lie in A, and the cardinal and size calculations below λ are also determined in A. These assertions are ordinary first-order assertions over A and are equivalent to <λ-supercompactness as computed in M (and W). This argument uses actual measures in the retained rank, not merely the downward absoluteness of a bare embedding claim.

Consequently every supercompact cardinal of W below λ lies in the range of S. By (1), there are λ-many of them. S enumerates a subset of λ of cardinality λ in M (the order type is absolute and equals λ), so dom(S)=λ. Both S and every e_α are canonically computable in M from A alone.

## 3. Coding z by the cofinal supercompact sequence

Choose λ_0 in the range of S above δ_0. Given the choice of λ_n, let r_n<η_{λ_n} be uniquely determined by

    e_{λ_n}(r_n) = z∩λ_n.

For any ordinals η,r with 0<η<λ and r<η, the indices η·q+r for q<λ are all below λ and unbounded in λ. The former assertion follows from cardinal arithmetic at the infinite limit initial ordinal λ; the latter follows from η·q≥q. Consequently one can choose a least q_n<λ such that

    λ_(n+1) := S(η_{λ_n}·q_n+r_n) > max(λ_n,δ_(n+1)).

Recursion in M yields the required sequence λ⃗. Each term is genuinely <λ-supercompact in M, the sequence is strictly increasing, and the last inequality ensures that it is cofinal in λ.

To recover z from the two allowed parameters A and λ⃗, compute S and the e_λ_n as above. Let i_n be the unique index of λ_(n+1) in S. Left ordinal division gives a unique quotient and remainder

    i_n = η_{λ_n}·q+r,  r<η_{λ_n}.

The remainder is r_n, by construction. Thus

    z = ⋃_{n<ω} e_{λ_n}( i_n mod_left η_{λ_n} ).       (2)

No chosen enumeration, coding bijection, δ-sequence, or auxiliary wellorder appears among the parameters of this recovery.

### Definability of the decoding

The singleton {z} is Σ1-definable from (A,λ⃗) in M. Here are the precise verification conditions in a single existential set-witness block.

* Supply ω and λ, verifying by bounded conditions that the former is the least nonzero limit ordinal and the latter is the union of the range of the given sequence.
* Supply the syntax and assignment witnesses and a full first-order satisfaction table for (A,∈). The recursion clauses for satisfaction are bounded over these supplied sets, finite formula codes, and A. Completeness of the syntax/finite assignment collection can be certified by the usual finite recursion on ω, with each next stage verified by bounded pair/successor tests. This is the ordinary Δ1 set-satisfaction computation in ZFC. The domain A is the given **full set**, not a guessed model.
* Using the table, verify that S enumerates in strictly increasing order exactly those ordinals of A satisfying the fixed first-order local-supercompactness formula of Section 2; its domain is λ. Membership and surjectivity are bounded over A or the supplied sets.
* For every n<ω, supply the ordinal η_{λ_n} and the wellorder isomorphism e_{λ_n}. Verify that its range consists of exactly those a∈A with a⊆λ_n, and that its order agrees with the fixed first-order definition of <_A as evaluated in A by the supplied table. Since the actual P(λ_n) is contained in A, this tests completeness with bounded quantification.
* Supply indices i_n, quotients, remainders, and ordinal arithmetic computation witnesses. The relations for ordinal arithmetic are Δ1 in ZFC, by set-sized recursion; equivalently supply the isomorphisms giving the required ordinal sums/products. Verify their local equations and the strict remainder bound. Supply the decoded values by lookup in e_{λ_n}.
* Finally verify that the candidate w⊆λ is exactly the union of the decoded values. This uses bounded quantifiers over w, λ, ω and the supplied lists.

All witnesses may be assembled in a single set using Replacement and Choice. The resulting conditions are bounded after putting the witnesses in the initial existential block, so give a Σ1 formula. Conversely any correct witness table is the actual table by recursion uniqueness; the two enumeration types and all ordinal divisions are unique, so any w satisfying the formula equals the right side of (2). The required witnesses exist in M by the preceding construction. This establishes the claimed singleton definability with precisely the two stated parameters. In particular, because Σ1 singleton definitions exist uniquely, this decoding is also Δ1 in M.

## 4. The thin set of size λ^+

This step is a direct version of the wellorder-code argument in Dimonte–Iannella–Lücke, Theorem 2.3, pp.5–6 (the source notes that the thin-set part alone needs only a countable limit of inaccessible cardinals). We include the argument in the actual space P(λ).

Inside M=L[z], use the canonical definable pairing of λ×λ with λ described in Section 2. Every x⊆λ codes a binary relation <_x on λ. For γ an ordinal, the assertion

    R(x,γ): x codes a wellordering of λ of order type γ

is Δ1 from λ. To see this, the positive assertion is certified by the order isomorphism to γ, and a failure is certified by a linear-order axiom violation, an infinite descending sequence, or an order isomorphism to an ordinal distinct from γ. The coding computations are Δ1, and non-wellfounded linear orders have decreasing ω-sequences in ZFC.

For every γ with λ≤γ<(λ^+)^M, choose the first code x_γ for R(x,γ) in the canonical constructible wellorder of L[z]. These codes exist because |γ|=λ. The proper initial segments of this canonical wellorder, including the set of predecessors of a given element, have their usual uniform Σ1(z) definition via the relativized constructible hierarchy. This is the same wellorder-initial-segment fact used in the source proof of Theorem 2.3: compute a sufficiently long L[z] hierarchy with its canonical ordered levels and the indicated initial segment using existential set recursion and bounded satisfaction checks.

Now set X={x_γ : λ≤γ<(λ^+)^M}. The definition can be given by the existential ordinal γ≥λ, a witness to R(x,γ), and a proper initial-segment computation witnessing that no earlier code satisfies R(-,γ). Because R is Δ1, this verification is Σ1 (the witnesses to non-R on the predecessor set can be collected into one set). The upper bound γ<λ^+ need not be stated: it follows from R(x,γ). Thus X is Σ1 from z and λ, and exactly one code occurs for each indicated order type, giving |X|=λ^+ in M. Substitute the Σ1 singleton definition (2) for z and the bounded supremum definition for λ, to obtain a Σ1 definition of X using only A and λ⃗.

## 5. Absence of a perfect embedding

We give an elementary boundedness proof, adapted to the present coding and equivalent to the source's wellorder-code boundedness method (Lemma 2.2). Equip ^ωλ with its topology of finite initial segments, and P(λ) with the topology whose basic neighborhoods decide an entire initial segment below some ordinal <λ. These are the source's topologies.

Suppose f:^ωλ→X were continuous. For s∈^<ωλ write [s] for its basic open neighborhood. Consider the set T of pairs (s,t) of finite sequences of ordinals below λ such that for **every** c∈[s], t is strictly descending in the ordering <_{f(c)}. An immediate comparison in <_{f(c)} is a test of one coordinate of the code f(c), a clopen condition in P(λ), so continuity allows any finite list of these comparisons to be certified by a sufficiently long s along a given c.

Order T by strict simultaneous end-extension in both entries. An infinite ascending chain would produce c∈^ωλ by the union of the increasing s's and an infinite descending sequence in <_{f(c)} by the union of the increasing t's, contradicting wellfoundedness of the coded order. Therefore, ordered by the reverse of strict simultaneous end-extension, T is wellfounded. Its cardinality is at most λ, so its rank is bounded by some ordinal β<λ^+.

Fix c∈^ωλ. The tree of all finite descending sequences for <_{f(c)} embeds in the extension ordering on T: for each t choose s_t an initial segment of c sufficiently long to certify the comparisons and strictly extending the already chosen s_parent(t). This recursion by finite length is possible by continuity. The rank of the empty sequence in the descending-sequence tree is exactly the order type of <_{f(c)}. Preservation of strict extension implies that it is at most the rank of the corresponding element of T, so all the order types of f(c), uniformly over c, are <β after enlarging the rank bound if necessary.

There are at most λ ordinals below β and X has exactly one representative for each order type. Hence |ran(f)|≤λ. But λ^ω>λ by König's theorem since cf(λ)=ω. Thus f cannot be injective. In particular X contains no range of a perfect embedding in the source's sense.

## 6. Exact extent of the result

The full countermodel M retains V_λ, and all large-cardinal, definability, cardinality and topological assertions in the conclusion are evaluated in that same inner model. The permitted extra parameter V_λ is essential to this proof: it verifies the correct local measures, ranks, complete bounded power sets and canonical enumerations, without trying to guess them by an existential initial-rank witness. The argument does **not** establish a Σ1 definition with parameters only in V_λ∪{λ⃗}. Hence it does not answer the unrestricted first clause and does not speak to the different I1 hypothesis in Q5.2. Nor does it contradict the source's Theorem 1.4: a sequence of <λ-supercompact cardinals in this countermodel is not assumed to be an I2 critical sequence.

The additional construction over the source's Theorem 2.3 is the ordinal-remainder coding of the constructibility parameter by actual <λ-supercompact cardinals. The thin-set argument itself is credited to the source. This also realizes the separate negative-route idea noted in the repository's existing GapIterationCriterion.md; its conditional positive criterion for specially compatible sequences is not disputed.

## Literature status and independent checking

Bounded literature review (29 December 2026): the 2026 published JSL article retains Question 5.1, with its strengthened parameter clause unchanged. The authors' publication lists, targeted title/question-number and subject searches, and the Hexagon API searches 'Descriptive properties I2', 'Dimonte Iannella Lücke', 'supercompact perfect set', 'I2 perfect set', '2311.00376', and 'supercompact counterexample' (all six returned zero entries) did not furnish a prior answer to this clause. The journal's Crossref cited-by list currently gives Schlutzenberg, *Low level definability above large cardinals* ([arXiv:2401.01979](https://arxiv.org/abs/2401.01979), 2026): the full-text discussion around Theorem 3.11 explicitly concerns the different I2 hypothesis and parameters in V_λ∪{V_λ}∪Ord, with a simply perfect (binary splitting) conclusion, not this answer under local supercompactness with cofinal-sequence parameters. The author's Q5 in §11 is a further question in that setting. Dimonte–Motto Ros, *Generalized Descriptive Set Theory at Singular Cardinals of Countable Cofinality* ([arXiv:2511.16188](https://arxiv.org/abs/2511.16188)), develops a different descriptive hierarchy; no answer to the stronger Q5.1 clause was found there. The source's Theorem 2.3, the 2011 Apter–Gitman–Hamkins theorem, and the repository's earlier conditional proposal are explicitly credited above. These are bounded checks, not a claim of exhaustive priority or external peer review.

Independent mathematical audit passed: the exact current stronger-parameter question, AGH Theorem 30(3), bounded HOD closure, rank-agreement and local supercompactness in L[z], ordinal-remainder coding and the Σ1 satisfaction certificates, canonical wellorder-code selection, and the well-founded descending-tree rank bound were checked separately. The first question and Q5.2 are not answered by this proof. No Lean or peer review.
