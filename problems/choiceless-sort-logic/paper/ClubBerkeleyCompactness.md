# Club Berkeley cardinals and fixed-level sort-logic chain compactness in ZF

**Candidate complete positive answer to Jonathan Osinski, *Compactness beyond choice and HOD*, [Question 7.3, arXiv:2609.25291v2, §7](https://arxiv.org/html/2609.25291v2#S7).** The question asks whether the characterization of club Berkeleyness in Theorem 4.9 remains equivalent for the sort logic L^{s,n}_{μω} at a fixed finite n. We prove yes, by including a bounded table of the true external satisfaction relation in a parameter fixed by the Berkeley embedding, instead of assuming that a general transitive target computes higher-sort satisfaction correctly.

Work in ZF. A structure with designated binary relation has relation type (M,R) when its reduct to that relation is isomorphic to (M,R), as in the paper. Use increasing-chain compactness of Definition 4.3(1).

**Theorem.** For a regular cardinal λ and every fixed finite n the following are equivalent: λ is club Berkeley; for every club C⊆λ and relation (M,R), some infinite cardinal μ∈C has L^{s,n}_{μω} μ-chain compact for relation type (M,R). The converse follows immediately from L_{μω}⊆L^{s,n}_{μω} and the source's Theorem 4.9. We prove the forward implication.

## 1. A uniform rank bound, without choosing a family of witnesses

Suppose λ is club Berkeley but the stated compactness fails for some C,(M,R). Rename the designated relation in every vocabulary to a common fixed natural-number coded token d, using distinct tags for other symbols. For every infinite cardinal μ∈C there is a vocabulary τ and theory T, increasing sequence f:μ→P(T) with union T, and a model of relation type (M,R) for each stage f(i), but no such model of T.

There is a rank V_η large enough to contain one such τ,T,f for each eligible μ and individual models of all its stages. For a particular counterexample tuple take for each i<μ the least ordinal rank bound containing a stage witness. Replacement bounds these ordinals, and the tuple fits into a rank as well. For each eligible μ take the least ordinal rank bound in which **some** counterexample tuple and all stage-model witnesses fit. These least bounds exist and again Replacement bounds them over the set of eligible μ. This does not require choosing a tuple or a model simultaneously for all μ. Choose a limit η above this bound, λ, the finite coding tags and the rank of (M,R), and let U=V_η. All finite tuple codes of members of U lie in U.

## 2. Freeze the external truth records

For fixed finite n, the full ambient satisfaction predicate of the sort logic in question is first-order definable in ZF: at the sort-quantifier-free level use well-founded syntax recursion on a set of subformulas and assignments in a structure, including full relation assignments by power sets if needed. At each higher finite sort level, quantification over a new set-coded domain and its relation assignments is an ordinary first-order set quantifier in the definition, using the already defined lower-level satisfaction predicate. Boolean combinations of those fixed-level formulas, including the allowed infinitary combinations, are evaluated by set recursion. Thus fixed finite n suffices for a single first-order definition; no uniform truth predicate for arbitrary sort levels is needed.

Form by Separation the set tables
    S={(τ,A,φ)∈U³ : A is a τ-structure, φ is a suitable fixed-level sentence,
                     and A satisfies φ in the full ambient sort semantics},
    F={(τ,A)∈U² : A is a τ-structure of relation type (M,R)
                   for the common designated symbol d}.
These truth and type tests are made in V, not in an unverified target model.

Apply Fact 4.8 (Bagaria–Koellner–Woodin, Lemma 3.3) to the finite tuple a=(U,S,F,(M,R)), obtaining a transitive set N containing a as a parameter-free definable element. It contains every element of U, including λ. Club Berkeleyness gives an elementary j:N→N with μ=crit(j)∈C. Because a is parameter-free definable, j fixes it, and finite tuple extraction is absolute, so it fixes U,S,F and (M,R). The critical point is an infinite cardinal in V: ω is fixed in this rank-containing transitive structure. If ν<μ were bijective onto μ, its graph would have rank below the limit η and be in U⊆N. Its image would be a bijection from the same ν onto j(μ), with all old values below μ fixed, impossible. Ordinal order preservation gives j(μ)>μ.

For this μ choose one of the counterexample tuples τ,T,f whose data and stage witnesses lie in U. The following assertion holds in N:
    f has domain μ, is increasing and has union T;
    for every i∈μ there is A∈U such that (τ,A)∈F
       and for every ψ∈f(i), (τ,A,ψ)∈S.
This involves only bounded quantification over U,S,F and the sets in the tuple; function graphs and coded tuple membership are expressed using bounded predicates. It is true by transitivity and the genuine external records. N is not being asked to interpret full sort satisfaction.

Elementarity transfers the assertion to j(f), j(T), j(μ), j(τ) with U,F,S unchanged. In particular the stage indexed by μ<j(μ) has some A∈U with (j(τ),A)∈F satisfying every ψ∈j(f)(μ) according to the fixed true table S. For every φ∈T choose i<μ with φ∈f(i). Since j(i)=i, we have j(φ)∈j(f)(i)⊆j(f)(μ). Therefore A **really** satisfies every image j(φ) in V.

## 3. Renaming the image theory

For each φ∈L^{s,n}_{μω}[τ], its image j(φ) is the same formula up to injective renaming of symbols (and relabeling of variables/sorts as appropriate). To verify this, at any infinitary Boolean node with constituent set X of size <μ, choose a bijection g:ν→X with ν<μ. Its graph lies in U by its rank bound and the fact that η is a limit ordinal. Elementarity maps it to a bijection from the same ν onto j(X), and j(g)(i)=j(g(i)) for i<ν because all those indices are fixed. Thus j(X) is exactly the pointwise image of X, with no extra constituents. Finite connectives, arities and first-order/sort-variable binding are respected by elementarity and the fixed finite syntax tags. Well-founded syntax induction yields the assertion, as in the small-syntax renaming lemma of the ordinary infinitary compactness proof.

Every actual symbol of j(φ) therefore lies in the pointwise image of τ, even if j(τ) is larger. Restrict A to that image vocabulary and rename back using the inverse of the bijection of τ onto its image. The resulting structure satisfies every φ∈T by syntax renaming invariance; its designated relation is unchanged since d is a finite token. It has relation type (M,R), contradicting the assumed bad theory. The equivalence is proved.

## Scope and provenance

The source's Fact 4.8, Theorem 4.9 and the elementary-embedding filtration argument are credited. The related ordinary Berkeley result for stronger logics in Theorem 4.7(4) suggests choosing a reflecting rank. The frozen truth table instead handles the arbitrary transitive self-embedding model directly, with no internal higher-sort semantics assumption. No AC or DC is used. The latest v2 still lists Q7.3; the author website updated 17 December 2026 lists the paper as submitted. Actual WRS corpus and TruReTuring searches, targeted IIS and ordinary literature checks found no matching answer (not every corpus was fully accessible). This is a complete candidate proof of the equivalence asked, not a statement about the consistency strength or existence of club Berkeley cardinals, and is subject to expert review.
