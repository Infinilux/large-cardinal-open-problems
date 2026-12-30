# Polynomial countermodels for monotone Gödel–Löb logic

**Status:** complete paper proof, pending independent review. Quantitative strengthening, not counted as a solution to a separately numbered open problem.

**Scope.** This sharpens the decidability result and aggregated completeness in [L. D. Beklemishev, *Path-independent choice and monotone Gödel–Löb logic: a preliminary report*, arXiv:2612.44633v1, §§6 and 10](https://arxiv.org/html/2612.44633v1). The source's Corollary 6.4 states decidability of mGL; its Theorem 11(iii), attributed to Denis Trofimov, states that the number of normal modalities needed in the aggregate can be bounded in terms of formula size, but gives no explicit rate. We give a direct quadratic world bound, cubic bound on the number of linear orders, and coNP-completeness. We also obtain the same complexity for independent fusions, allowing the modal indices as part of the input. No assertion about the complexity of the fixed-`n` aggregate fragments separately is needed.

## 1. The algebras used as countermodels

Write L for mGL, its proper variant mGL plus □⊤, or a fusion with one such choice of logic for each distinct modal index. A fusion has all the respective axioms and rules for each index and no axioms connecting different indices. In particular, for each box the unique non-Boolean rule is monotonicity and the Löb axiom is □(□D→D)→□D. We use the consequence □D→□(D∧□D) established in Beklemishev's Lemma 6.2. Everything below could instead take this stated consequence as a derived rule. Classical propositional logic and modus ponens are always available.

A model for a particular modal index on a finite universe W consists of an active subset P⊆W and a finite collection of strict total orders on P. If P is nonempty, require a nonempty collection. At a point w, □A is true if w∈P and in at least one of those orders every point preceding w satisfies A. If P=∅, the box is constantly false. Set P=W for any index whose logic is proper.

This defines an mGL operator, including when P is proper. It is manifestly monotone. Suppose an order witnesses that w satisfies □(□A→A), and some predecessor in that same order does not satisfy A. Take the first such predecessor v. All its predecessors satisfy A, so v satisfies □A, and hence fails □A→A. This contradicts the choice of order. Thus the chosen order witnesses □A at w, verifying Löb's axiom. If P=W then □⊤ is valid as well. This verifies soundness for each independent modality.

In the unimodal case the model is literally a finite Plott space. For a set A, let C(A) be the union, over the orders, of their first points of A∩P, or ∅ if there are none. It is contracting. The first point of A∩P for any one order belongs to C(A), so finding the first point of (A∪B)∩P gives the same result if A is replaced by C(A). Taking the union of these winners proves C(C(A)∪B)=C(A∪B), the path-independence identity. It is proper when P=W. The source's formula x∈□A iff x∈C((W∖A)∪{x}) gives exactly the box above. No cut-elimination or structural weakening theorem is needed for our upper bound.

## 2. Boolean types from the pair table

Fix an L-nontheorem F. For each modality `m` occurring in F, take its distinct boxed subformulas Bᵢ=□ₘAᵢ and adjoin Bₜ=□ₘ⊤ if it was not already present. Write Iₘ for the index set of these boxes and t=t(m) for the distinguished index. Let bₘ=|Iₘ| and b=∑ₘ bₘ.

For purposes of Boolean evaluation, treat every distinct boxed subformula on these lists as a propositional atom, retaining the actual propositional variables in F. A **type** is an assignment to these atoms satisfying the following finite collection T:

* Bᵢ→Bⱼ whenever i,j∈Iₘ for the same m and that implication is an L-theorem;
* Bₜ for each proper m.

The operands Aᵢ and F are evaluated by their Boolean expressions under this convention. Every formula in T is itself an L-theorem. If a Boolean expression in these subformulas holds at every type, its corresponding modal formula is an L-theorem: apply the propositional consequence to the finite assumptions T and substitute the original boxes back for their atoms. Because F is not an L-theorem there is a type v★ falsifying it. There is no assumption that the theorem-defined table is decidable or efficiently computed; it is only used to prove existence of a short certificate that does not contain the table.

## 3. Short ordered prefixes

For the rest of this section fix m and suppress it from the notation □. For each i∈Iₘ put
```
J_i = { j ∈ I_m : B_i → B_j is not an L-theorem }.
```
We construct a sequence Uᵢ of at most bₘ types with these properties:

1. Each term satisfies both Bᵢ and Aᵢ.
2. For each term v of Uᵢ and each j∈Iₘ with Bⱼ false at v, some strictly earlier term of Uᵢ makes Aⱼ false.
3. For every j∈Jᵢ a term of Uᵢ makes Aⱼ false.

Start with the empty sequence, and let J be the indices in Jᵢ for which no term has yet made Aⱼ false. If J≠∅, there is a type that satisfies Bᵢ, Aᵢ, and all Bⱼ with j∈J but makes at least one Aⱼ with j∈J false. Otherwise, writing D=∧_{j∈J} Aⱼ, the implication
```
B_i ∧ A_i ∧ (∧_{j∈J} B_j) → D
```
holds at every type and hence is an L-theorem. Monotonicity gives □D→Bⱼ for each j∈J, so
```
(B_i ∧ A_i) → (□D → D)
```
is an L-theorem. Apply monotonicity, then □Aᵢ→□(Aᵢ∧□Aᵢ), and then Löb's axiom. This gives Bᵢ→□D and consequently Bᵢ→Bⱼ for each j∈J, contrary to J⊆Jᵢ.

Append a type so obtained. Any Bⱼ it makes false has j∈Jᵢ because Bᵢ is true and the type respects the pair table. Moreover j∉J since every Bⱼ from J is true. Thus an earlier term already makes Aⱼ false. Remove from J all indices whose Aⱼ the new term makes false; at least one is removed. This proves the construction and the three properties. A newly chosen type is different from all earlier types in the same prefix, because it makes a previously unwitnessed Aⱼ false. The distinguished prefix Uₜ witnesses every possible false same-index box at an active type: if v(Bₜ)=1 and v(Bⱼ)=0 then j∈Jₜ.

## 4. The countermodel and bounds

Use as W the type v★ and all types used in all Uᵢ, identifying identical types if desired. Thus
```
|W| ≤ 1 + Σ_m b_m² ≤ 1+b².
```
For m take Pₘ={v∈W:v(Bₜ)=1}. This is all W when m is proper. If w∉Pₘ then every m-box Bᵢ has value zero at w by the provable implication Bᵢ→Bₜ (monotonicity). Every term of Uᵢ is in Pₘ because it makes Bᵢ true. If Pₘ is empty, use the constantly false box. Otherwise, for each (w,i) with i∈Iₘ and w(Bᵢ)=1, put one order on Pₘ in the family for m:

* list Uᵢ first in its specified order;
* list w next if it has not already appeared;
* append Uₜ in its specified order, skipping repetitions;
* append the remaining elements arbitrarily.

Every false Bⱼ at any point of this order has a strictly preceding point that makes Aⱼ false. On Uᵢ this is property 2. If w is appended, Bᵢ is true there, so each false Bⱼ at w lies in Jᵢ and is witnessed in Uᵢ. For a newly listed term of Uₜ, its witnesses among earlier terms of Uₜ are already listed, even if those earlier terms have been skipped as duplicates. Finally Uₜ supplies witnesses for every possible false m-box on all remaining active worlds. Thus no order accidentally validates an m-box assigned false. Conversely, the order designated by (w,i) makes Bᵢ true at w: every point before w is among terms of Uᵢ and hence makes Aᵢ true. This is also true when w occurs in Uᵢ rather than being appended. Give propositional variables the values assigned in each world. Induction on the subformulas, now including operands of boxes, shows that the semantic values at every world agree with its type. In particular F fails at v★.

There are at most bₘ|W| orders for any m, and the total is at most b(b²+1). These bounds apply whether the input formula is written as a tree or supplied as an acyclic directed graph of shared subformulas. If no modality occurs, the construction reduces to a single classical countervaluation.

For proper unimodal mGL, all constructed orders have the same carrier W. Give each such order a normal box, with the strict accessibility relation from a point to its predecessors. Each is a finite strict linear GL-frame, and is also a GL.3-frame of the kind used in §10. Reading the original box as the disjunction of these normal boxes gives the countermodel just constructed. It follows that in Theorem 11(i)–(ii) it is enough to consider n=b(b²+1) (or n=1 for modal-free formulas); smaller order lists can be padded with duplicates without changing the aggregate. The qualitative boundedness assertion itself, and the fact that a constant bound is impossible, are credited to Trofimov in the source.

## 5. Complexity and the choice language

A finite model can be certified by its worlds' propositional valuation, active subsets, and explicitly listed orders. The polynomial bounds above make this an NP witness for nontheoremhood: modal evaluation scans the order down to each tested world and checks the operand's already-computed value at every preceding point. Boolean and modal subformulas are evaluated bottom-up. Soundness was verified directly in §1, so no uncheckable table or proof is part of the certificate. The pure propositional fragment is classical, as shown by one-point models with arbitrary truth assignments; ordinary propositional tautology gives coNP-hardness. Hence mGL, proper mGL, and the indicated independent fusions have coNP-complete validity.

Beklemishev's Corollary 6.5 identifies Plott logic with the corresponding mGL fragment using C A := A∧□¬A. The translation need not be expanded into a tree: translate each input subformula once and use pointers to its translation at each of the at most two sites in the macro. It makes a DAG of linear size. The same countermodel argument and polynomial evaluation therefore give coNP-completeness of Plott validity, with propositional tautology again providing the lower bound.

**Provenance.** The original preprint explicitly credits the finite Plott completeness and cut-free sequent results to Shamkanov and the aggregation theorem to Trofimov. The calculation above gives a quantitative countermodel proof without assuming either cut-elimination or a published proof of those results. The cited preprint has no complexity classification or explicit numerical model/order bound. Searches for both statements and the author's announced companions found no matching public source; this note makes no claim about unpublished companion manuscripts.
