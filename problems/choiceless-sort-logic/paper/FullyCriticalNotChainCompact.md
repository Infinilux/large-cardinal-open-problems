# A fully critical cardinal need not give chain compactness of L_{κκ}(Q^WF)

**Candidate negative solution to Duncan–Karagila–Osinski [Question 3.4](https://arxiv.org/html/2612.26418v1#S3), *Characterising large cardinals via compactness in ZF*, arXiv:2612.26418v1, Dec. 16, 2026.** We show, relative to the same measurable-cardinal consistency assumption as the Karagila–Yuan symmetric model, that a fully critical cardinal need not yield κ-chain compactness for L_{κκ}(Q^WF).

The known symmetric construction is credited throughout to Karagila–Yuan. The new bridge is a single countable-quantifier sentence in the elementary-diagram argument. In particular, we do not simply infer countable closure of a successor-rank target from the closure of a larger target.

## 1. The known model and its specific obstruction

Use Karagila–Yuan, *Critical embeddings*, Monatsh. Math. 211 (2026), 407–415, [DOI](https://doi.org/10.1007/s00605-026-02215-0), [official-version PDF, Theorems 2.3, 3.1 and 3.3](https://eprints.whiterose.ac.uk/id/eprint/244229/8/s00605-026-02215-0.pdf). Begin in their ground ZFC+GCH model with a measurable κ (the same standard relative consistency starting point as their theorems). They build a symmetric extension W with an amenable lift j₀:W→N of a ground normal-measure ultrapower. This is explicitly part of the proof of Theorem 3.1; Theorem 3.3 uses the same W. Since j₀ is elementary and amenable and crit(j₀)=κ, its restriction to V_α^W belongs to W, is elementary into j₀(V_α^W), and that target is a transitive set in W. Hence κ is fully critical in W, in the exact sense of the newer source's §2. No implication from mere criticality to full criticality is assumed.

We need the specific obstruction in the proof of Theorem 3.3, not merely its stated no-closure conclusion. In W let C denote their sequence of sets C_α of Cohen subsets at the inaccessible non-Mahlo stages below κ, regarded as an indexed family (or a sequence on that set of stages). It belongs to V_{κ+1}^W: the entries are sets of subsets of α and the stage indices are below the limit κ, so the ranks of the coded entries are below κ. In W every nonempty C_α is Dedekind finite. This is the ordinary finite-support argument in the construction: if a hereditarily symmetric name were a one-to-one ω-sequence of different members of a fixed C_α, its finite support at α could not include the indices of all these members. Strengthen a condition to decide an entry with index outside the support. Swap its index with a fresh index outside the support and outside the coordinates used by that condition. The swap fixes the name of the sequence, and the old and swapped conditions are compatible (all changed information is at disjoint fresh coordinates); they would force that entry to be two distinct Cohen subsets, a contradiction. 

The proof of Theorem 3.3 states that for **any** elementary e:V_{κ+1}^W→N' with critical point κ and transitive N', there is a stage α with y=e(C)_α∈N' such that y is Dedekind finite in N' but not in W. Specifically the proof obtains a well-orderable subset in W of size at least κ⁺ from the relevant supported name. We use that external infinitude witness and the same fixed family C. This is precisely the published obstruction, with no additional forcing construction required.

## 2. A countable-quantifier consistency sentence

All further work is inside W (including the interpretations of infinitary logic). Let β=κ+κ and A=V_β. We have cf(κ)>ω. One can see this without AC: if f:ω→κ were cofinal, a fully critical embedding at a rank containing f would fix its values and ω and would make j(f) cofinal in j(κ) in a transitive target, impossible since its unchanged range is bounded by κ<j(κ). Hence cf(β)>ω, and every ω-sequence of elements of A, taken in W, has its graph in A, by the rank bound on its entries and the finite rank overhead of the ordered pairs.

Let DF(y) abbreviate the ordinary first-order assertion that there is no injection from ω into y, using the standard bounded function/injectivity tests and the natural-number ordinal (also available as a named constant). Consider the sentence
    χ = ∀y( DF(y) → ∀(x_n)_{n<ω} [
                           (∧_{n<ω} x_n∈y) → ∨_{n<m<ω} x_n=x_m
                        ]).
This is in L_{κκ}; it needs only countable quantification and conjunctions, since κ>ω. In the genuine rank A it is true. Indeed if any tuple of pairwise distinct x_n in y exists in W, its graph is in A and witnesses failure of DF(y) there. We will use χ only to prevent a transitive target from mistakenly concluding that a set is Dedekind finite when an external ω-sequence of its members is present.

## 3. The increasing chain of satisfiable theories

Work over the language {E} with constants c_a for a∈A and an extra constant d. Take the full **first-order** elementary diagram of (A,∈,c_a) and the sentence Q^WF xy E(x,y) asserting genuine well-foundedness. Add χ, with E as membership, and sentences naming every ordinal γ<κ. To be explicit, for any γ<κ define a formula δ_γ by recursion
    δ_γ(x) = [∀y(E(y,x) → ∨_{η<γ}δ_η(y))]
             ∧ ∧_{η<γ}∃y(E(y,x)∧δ_η(y)).
The second conjunct ensures actual existence of all members even if a transitive target is small. This lies in L_{κω}, since each γ<κ is well-orderable of size below κ. In a well-founded extensional collapse it identifies exactly the ordinal γ by induction. Include δ_γ(c_γ) for all γ<κ.

Finally require d to be an ordinal strictly below c_κ, and for each ξ<κ form T_ξ by requiring also c_γ E d for all γ<ξ. Thus all theories have the same first-order diagram, well-foundedness, χ and ordinal naming; their last group of sentences is increasing. Every T_ξ is satisfiable by the genuine A with d=ξ. This is the chain in the definition of κ-chain compactness, not a different notion of compactness and no choice of arbitrary models is needed.

Suppose L_{κκ}(Q^WF) were κ-chain compact in W. The union would have a model. Its first-order extensionality and genuine Q^WF allow Mostowski collapse onto a transitive set M. Infinitary satisfaction, including χ, is invariant under this isomorphism. From the elementary diagram, the assignments a↦c_a^M define an elementary map j:A→M. The δ_γ ensure j fixes γ<κ. The ordinal d in M contains every γ<κ and is strictly below j(κ), so κ≤d<j(κ). Thus crit(j)=κ.

## 4. Contradiction at the published finite-support obstruction

The restriction e=j|V_{κ+1} belongs to W. Its target N'=j(V_{κ+1}) is a transitive set and the restriction is elementary: relativize each first-order formula to V_{κ+1} in A and transfer by j; transitivity and bounded satisfaction on the specified set ensure the usual relativization is correct. Transitivity of N' follows also from elementarity of its defining transitivity assertion in M and transitivity of M.

Apply the precise obstruction from §1 to e. There is y=e(C)_α∈N'⊆M for some stage α such that a sequence of pairwise distinct members of y exists in W. In A every indexed nonempty C_α is Dedekind finite: this is true in W by finite support, and a counterexample injection in A would also be one in W, by transitivity and the ordinary bounded function tests. Therefore elementarity of the full j:A→M implies M satisfies DF(y) for this very y, using its assertion that every nonempty entry of j(C) is Dedekind finite. Function evaluation is absolute here in the transitive M, and e(C)=j(C).

But the external (in W) distinct ω-sequence of points of y has all its entries in M, since y∈M and M is transitive. For the full infinitary semantics in W it furnishes an assignment to the countable universal block of χ. The antecedent is true and every disjunct in its consequent is false. Hence M fails χ, a contradiction.

The chain of satisfiable T_ξ therefore has no model for its union. In the same W, κ is fully critical, proving the asserted relative consistency of failure of the implication in Question 3.4. The countable tuple need not itself be a member of M, and we have not assumed that the successor-rank set j(V_{κ+1}) is closed under arbitrary sequences.

## Scope and provenance

Karagila–Yuan's construction and Dedekind-finite obstruction are existing published results, explicitly cited already by Duncan–Karagila–Osinski. Their newer Theorem 3.1 supplies the elementary-diagram method. The additional sentence χ bridges the specific obstruction to the stronger chain-compactness question. This is a **relative-consistency negative answer**, not an absolute ZF refutation of full criticality, nor a solution of Q3.3, Q5.4, or Conjecture 6.5. The source's current v1, its exact definition of fully critical and its Question 3.4 were checked; public WRS and TruReTuring indexes and targeted literature searches found no matching use of χ for this question. Expert review and further priority checking remain appropriate.
