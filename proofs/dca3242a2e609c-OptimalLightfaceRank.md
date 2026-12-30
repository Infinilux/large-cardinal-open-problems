# Optimal effective complexity of fixed back-and-forth types

**Candidate paper solution, not yet externally refereed.** This addresses Chen–Gonzalez–Harrison-Trainor, [Optimal Syntactic Definitions of Back-and-Forth Types, Question 1.4](https://arxiv.org/html/2505.00893v2#S1).

For every nonzero computable ordinal α, the optimal **uniform worst-case lightface** rank of both fixed-computable-structure sections
```
{N : M ≤_α N},       {N : N ≤_α M}
```
is Π⁰_{2α}, with ordinal multiplication 2α = 2·α on the left. More precisely, there is a single computable M (in a computable relational language, depending on α) for which neither section is Σ⁰_{2α}. For all successor α we prove hardness by a uniform computable family of computable presentations indexed by natural numbers. For limit α we prove the rank lower bound via the original paper's boldface-hard example and a computable presentation. This is a worst-case statement, not a claim that every individual computable M realizes the maximum, nor a claim of continuous Π⁰_{2α}-completeness where the known boldface bound is smaller.

The upper bound is the usual effective back-and-forth recursion, recalled in the source before Question 1.4. Fixing a computable diagram of M does not increase the lightface rank.

## 1. A fixed left structure at finite levels

Use the actual two-parameter construction *inside* the proof of the source's Lemma 2.1, not its final Wadge reduction. For a Π⁰_{2n} predicate U on natural numbers, let the source's real variable x be fixed to the computable zero real. Its construction at parameter n+1 yields a structure A independent of the integer i and structures B_i with

* i∈U implies A ≥_{n+1} B_i, hence A≤_n B_i;
* i∉U implies B_i≱_n A, hence A≰_n B_i.

These are exactly the two inductive properties established in the source's Section 2. In the base (n=1), write i∈U iff ∀m∃j R(i,m,j) for computable R. The source's unary-predicate structure A has infinitely many replicas of each potential witness labelled (i',m,j); the unary predicate labelled (i',m) holds of that witness exactly when R(i',m,j). B_i has additionally a witness in each predicate (i,m). The diagrams are computable without deciding whether a predicate is inhabited. For the recursive step the source decomposes U by its outer ∀m∃j, builds the lower rank structures uniformly from the resulting predicates, and uses tagged sorts and equivalence classes with infinitely replicated copies. Each tuple of addresses determines which component it is in, and relation membership is computed using its component's diagram. Thus A and the entire family (B_i) have computable diagrams uniformly. This argument relativizes to every oracle.

Choose a Π⁰_{2n}-many-one-complete U⊆ω. If {N:A≤_n N} were lightface Σ⁰_{2n}, pulling it back along the computable map i↦B_i would make U Σ⁰_{2n}, a contradiction. The upper bound is therefore optimal.

## 2. Changing the fixed side without loss of rank

We use the following tagged-sum fact for arbitrary ordinal β≥1 in relational languages without constants or nullary symbols. Tag disjoint component domains by unary predicates P_j and interpret all old relations on mixed-component tuples as false. For corresponding tuples a,b in the two tagged sums S,T, if their local restrictions satisfy (S_j,a_j)≤_β(T_j,b_j) for every j, then (S,a)≤_β(T,b). Conversely a global relation implies each local one.

Here are details that handle the source's finite atomic fragment convention at level zero. Prove sufficiency by induction on β. Given a challenge tuple d in T and γ<β, split d into its restrictions by tag. Use each local relation to find a matching tuple, then combine the responses. For γ≥1 the inductive hypothesis applies to all restricted tuples, using monotonicity for unvisited tags. For γ=0 the global finite quantifier-free fragment can mention atoms that occur later in the enumeration of a local fragment of smaller tuple size. For each affected tag list the finitely many required within-tag local atoms (with tuple positions renumbered). Pad its challenge tuple with enough repetitions of an available element to ensure that every one of these atoms is included in the level-zero fragment for the padded tuple. If a tag has no elements mentioned then it has no non-nullary atom requiring a check. Apply the local relation with γ=0 to the padded tuple, then discard the additional response entries. Mixed-tag old atoms are false on both sides, equality across tags is false, and tag atoms agree. All global required atoms therefore agree. The recursive clause proves the result. Necessity follows from the characterization by infinitary Π_β formulas in the source's Theorem 1.2: relativize every quantifier to a fixed tag, a transformation preserving rank, and restrict to that component.

Now make a fixed structure D as the tagged sum of all B_j. Let C_i be the same tagged sum with A in place of B_i in exactly the i-th component. The family C_i is computable uniformly and
     
    C_i ≤_n D   iff   A ≤_n B_i   iff   i∈U.

This gives the other fixed-side lower bound. Add an outer pair of tags containing A and D respectively, to obtain a single computable M witnessing both sections: vary only the appropriate one of the two components while keeping the other equal.

## 3. Successor ordinals after a limit

Write α=λ+n, where λ is a nonzero computable limit ordinal and n≥1. Then 2α=λ+2n. Work with a fixed effective ordinal presentation, and the jump-index convention of Montalbán, *Computable Structure Theory: Beyond the Arithmetic*, Lemma V.15 and Theorem V.16 ([PDF, printed pp. 77–78](https://math.berkeley.edu/~antonio/CSTpart2.pdf#page=103)). In that convention J=0^(λ+1) is Σ⁰_λ-complete, and J-computable predicates are Δ⁰_{λ+1}. The next existential and universal levels are c.e. and co-c.e. in J; finite alternations yield Π^{0,J}_k=Π⁰_{λ+k} for k≥1. This follows from the effective union definition of Σ_{λ+1} using lower Π levels and the finite-oracle-query definition in the reverse direction. The choice of J, rather than the unshifted limit join, is important.

Take a Π⁰_{λ+2n}-complete set U⊆ω and apply Section 1 relative to J. We obtain J-computable A and uniformly J-computable B_i in a fixed computable relational language, with i∈U iff A≤_n B_i. As the source explicitly does in Lemma 5.9, replace these structures by effectively bi-interpretable graphs, preserving all positive back-and-forth ranks. For the underlying uniform graph construction see Montalbán, [*Computable Structure Theory: Within the Arithmetic*, Theorem VI.27](https://math.berkeley.edu/~antonio/CSTpart1.pdf#page=121); the infinitary Σ₁ bi-interpretations transfer the rank by the pullback theorem (Beyond the Arithmetic, XI.7 and XI.9). Their diagrams are jointly J-computable, not merely individually presentable: the edge relation on triples (t,a,b), where t=0 codes A and t=i+1 codes B_i, is a single Δ⁰_{λ+1} predicate.

Apply precisely the λ-jump-inversion construction Φ_λ in the source's Definition 5.1 and Theorem 5.2. To see that the output diagrams are genuinely computable, use the effective construction underlying it:

* Montalbán's [Lemma X.14](https://math.berkeley.edu/~antonio/CSTpart2.pdf#page=226) gives computable rigid linear orders L₀,L₁ equivalent at λ, incomparable at λ+1, with effective back-and-forth data through λ.
* The effective Ash–Knight pair-of-structures theorem in [Theorem VIII.8](https://math.berkeley.edu/~antonio/CSTpart2.pdf#page=164) uniformly codes a Δ⁰_{λ+1} predicate by computable copies of L₀ or L₁ according to its truth value. This is used at [the construction in Chapter X.3](https://math.berkeley.edu/~antonio/CSTpart2.pdf#page=225). Apply it to the one joint edge predicate above, with all parameters included in the natural-number index.
* A copy of Φ_λ has named-by-predicate base points a, and disjoint infinite blocks B_{a,b}; the four-place relation R(a,b,·,·) makes B_{a,b} a copy of L₀ for an edge and L₁ for a nonedge. Code addresses by computable tuples. Since the pair theorem supplies the block diagrams uniformly computably, the resulting fixed structure A* and all varying B_i* have ordinary computable atomic diagrams, without J. They have the required isomorphism types.

The original paper's Theorem 5.2(3) is the exact equivalence, not only a one-sided implication:
     
    A ≤_n B_i   iff   Φ_λ(A) ≤_{λ+n} Φ_λ(B_i).

It follows that i∈U iff A*≤_α B_i*. This gives the required lightface lower bound, and the tagged-sum argument of Section 2 works verbatim at α. It also gives a single fixed computable witness for both directions.

## 4. Nonzero computable limit α=λ

The source's Lemma 4.6 already supplies a fixed structure M, a tagged union of the well-orders ω^{δ_i} for a sequence δ_i cofinal in λ, for which the two equal λ-sections are boldface Π⁰_λ-complete. We must only ensure that M can be chosen computable.

Choose a computable well-order W on ω with order type λ. For each i, let the initial segment W_i lie below the W-maximum of the first i+1 natural numbers. Its order type δ_i is computably presented and these types are cofinal in λ. Repetitions are harmless (one can pass to the strictly increasing sequence of new maxima computably). Present ω^{δ_i} as the finite nonincreasing lists of elements of W_i (the exponents in Cantor normal form, repeated to encode positive finite coefficients; the empty list is zero). Membership and the lexicographic ordinal order of these lists are computable uniformly in i. The tagged disjoint union has a computable infinite domain, reindexable onto ω, and exactly the isomorphism type required in Lemma 4.6 for the resulting cofinal sequence. The original boldface hardness for this M implies in particular that neither section is lightface Σ⁰_λ. Since 2λ=λ, the lightface upper bound is optimal. No uniform numeric many-one hardness at the limit is needed or asserted here.

## Scope, relation to the source and priority

This resolves the worst-case effective rank asked in Question 1.4, for both one-sided sections over all nonzero computable ordinals. It also implies Conjecture 3.3(1),(4) on finite maximal ranks. The claims in 3.3(2),(3) asking for existence of structures at the *lower* exact rank 2n−1 are not implied by higher-rank examples, and are not claimed here. The source has a repeated Π-symbol in 3.3(2); we do not infer a different theorem from that typographical issue. Nor is Conjecture 3.4 (specific Scott-sentence examples) settled here.

The fixed-side extraction is from the internal construction of source Lemma 2.1; ordinal inversion, graph interpretation and upper bounds are credited to the above original literature. The new combination is the fixed-index extraction, the computably uniform side reversal and the explicit effectiveness transfer. Searches of the actual WRS research and answer indexes, IIS, TruReTuring, Transoperability, targeted arXiv and other accessible public indexes did not locate an exact existing solution; this is not a guarantee of priority. No Lean code or external referee verification yet.


## Literature correction (2026-12-27)

The worst-case upper/lower rank question is **already answered** in Andrews–Gonzalez–Zhu, [Infinite Belligerent Jump Inversion and Computable Scott Analysis, arXiv:2607.10935, Theorem 1.6 and §5.3](https://arxiv.org/html/2607.10935v1#S5.SS3), explicitly resolving Chen–Gonzalez–Harrison-Trainor Q1.4 for computable α≥2; see also Harrison-Trainor, [Unfriendly jump inversions, arXiv:2505.23613, Theorem 1.11](https://arxiv.org/html/2505.23613#S4.SS2) for finite levels. This note is an independent alternative route and its additional formulations are not treated as a new complete solution or counted toward the candidate-open-question total. Priority and further consequences require separate attribution review.
