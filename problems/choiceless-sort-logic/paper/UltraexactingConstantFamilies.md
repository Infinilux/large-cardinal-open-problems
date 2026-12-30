# Uniform OD constant-expansion chain compactness and ultraexacting cardinals

**A different compactness characterization answering Osinski, Question 7.4.** The source is Jonathan Osinski, [*Compactness beyond choice and HOD*, arXiv:2609.25291v2, §7, p. 22](https://arxiv.org/pdf/2609.25291v2#page=22), Question 7.4: “What is a compactness characterisation of ultraexacting cardinals?” The large-cardinal definition used here is Aguilera–Bagaria–Goldberg–Lücke, [*Large cardinals beyond HOD*, arXiv:2509.10254v1, Theorem 3.1 (p. 7) and Definition 3.2 (p. 8)](https://arxiv.org/pdf/2509.10254v1#page=8). In ZF, Definition 3.2 is the OD-predicate definition; Theorem 3.1 relates it to the usual ultraexacting definition in ZF with DC at λ, hence in ZFC.

This note establishes a uniform-family compactness principle with **only extra constant names**, not the unrestricted-extra-vocabulary principle in `UltraexactingCompactness.md`. The accompanying Lean theorem formalizes this new narrower characterization, not that stronger paper theorem. It does not reprove ABGL Theorem 3.1 or the already known I0 equiconsistency, and it does not claim priority against all unpublished work.

## Statement

Work in ZF. Fix an infinite cardinal λ and let X = V_(λ+1). For every ordinal-definable A ⊆ X, use the fixed base (X, ∈, A). Equivalently, use its single binary relation E, with E(x,y) meaning x ∈ y or (x = y and x ∈ A). Foundation ensures that the diagonal recovers A and the off-diagonal recovers membership; this is a definitional translation of first-order languages.

Extend this fixed reduct by constant names c_x for all x ∈ X. A model of a theory over this extension means an expansion of the *same actual rank structure*, i.e. the interpretations of the constant names form an arbitrary function g : X → X. They need not be OD.

### Rank-coded finitary sentences

Fix four distinct natural tags, called pos, neg, mem and ne. Use the definable rank-preserving flat ordered-pair convention of the formalization. A standard signed constraint consists of:

- a natural number z encoding an ordinary finitary first-order formula φ in the base binary-relation language;
- a natural number b bounding the variable indices occurring in φ;
- a flat prefix p encoding b constant names in X;
- tag pos or neg.

Decode it as a requirement that φ hold, respectively fail, when its supported free variables receive the values of the indicated constant names under g. This is an ordinary closed formula with named constants (a negated ordinary closed formula in the neg case). The full padded assignment may be chosen arbitrarily beyond the support bound, without changing its truth. The two extra atomic constraint codes mem and ne represent c_l ∈ c_r and c_l ≠ c_r. They are also ordinary first-order sentences in the fixed reduct. These tags distinguish the formats; no additional expressive principle is being assumed.

For an actual internal set model of ZF, all the finite formula programs, natural formula numbers, support bounds and finite prefixes just described belong to that model. In particular the implementation does not restrict quantification to the host Lean's standard formula trees. Nested flat pairs keep the code of each constraint inside X. Actual satisfaction is the set model's ordinary internal Tarski satisfaction, after composition with the constant interpretation.

### Uniform OD family compactness (UCP)

For every OD A ⊆ X and every OD B ⊆ X, and every choice of four distinct natural tags as above, read from B a jointly coded family of theories T_(μ,i). Here μ ranges over ordinals with ω < μ < λ and i < μ; T_(μ,i) consists of those rank-coded constraints q ∈ X for which the flat triple (μ,i,q) belongs to B.

Suppose:

1. At all such μ,i the indicated constraints are well formed.
2. For each μ the stages are increasing in i.
3. Every stage has an expansion model of the specified fixed rank structure.

Then for some **limit ordinal** μ with ω < μ < λ, the union of the stages at this μ has an expansion model. The strict limit restriction in the conclusion is important: a successor-indexed chain has a last stage and gives no useful compactness.

**Theorem (ZF).** UCP is equivalent to ultraexactness of λ in ABGL Definition 3.2.

This is a uniform-family chain compactness characterization, rather than a claim of unrestricted compactness or an equivalence for arbitrary varying vocabularies.

## Proof

### Ultraexactness implies UCP

Fix the base predicate A, the OD family-code predicate B, and the tags. Apply the OD-predicate characterization of ultraexactness to B itself. Obtain j : (X,∈,B) → (X,∈,B) with critical point μ < λ. A nontrivial such embedding has a critical point above ω which is a nonzero limit ordinal. It fixes the largest ordinal λ of its rank domain; hence μ' = j(μ) satisfies μ < μ' < λ. It fixes i < μ and every internal natural number.

For any q ∈ T_(μ,i), preservation of flat pair coding and B-membership implies that j(q) belongs to T_(μ',i). The syntactic effect of j on a signed constraint is exactly to rename its supported constant labels by j, leaving the formula number, support length and sign fixed. A precise proof uses induction over the ambient model's internal ω to transport the encoded finite prefix. The direct atomic constraint formats clearly obey the same transport.

By increase of the stages, all these image constraints belong to T_(μ',μ). The latter stage exists because μ < μ' and, by hypothesis, has a model g' interpreting the constants on the original fixed base (X,∈,A). Interpret the old constant labels by g = g' ∘ j. Actual function composition and the prefix-support lemma give that the truth of every old constraint under g equals the truth of its image constraint under g'. This is ordinary renaming of named constants; it does not assert preservation of A by the particular j chosen for B. Thus g satisfies the whole union at μ.

### UCP implies ultraexactness

Fix OD A ⊆ X, and the fixed rank structure. Choose four distinct natural tags, and use a canonical flat name label h(x) = pair(pos,x) for every x ∈ X. Let d = pair(neg,pos) be a fresh label, not in the image of h. Flat coding keeps all labels in X and h is injective.

Form the full signed elementary diagram D of (X,∈,A) on the labels h(x): for every ordinary internal formula program and every padded assignment u of its variables, put into D the appropriately signed formula with supported labels h ∘ u. Also put c_h(x) ≠ c_h(y) into D for every distinct x,y ∈ X. These are allowed direct ne constraints. This ensures that any satisfying expansion induces an injective elementary map on X, not merely a partial map.

For every ω < μ < λ and i < μ, put into T_(μ,i) the entire D together with

- c_d ∈ c_h(μ);
- c_h(ξ) ∈ c_d for every ξ < i.

Each local theory is satisfied by the interpretation c_h(x) = x, c_d = i, and a fixed default value elsewhere. The stages increase. The jointly coded family B is a subset of X by the rank-safe triple construction. Moreover B is OD: X, ω and the four tags are OD; the structure code for (X,∈,A), the naming map h, the fresh label d and the family B are each uniquely defined by a fixed first-order formula from finitely many earlier OD parameters. In the implementation B is obtained by actual separation in ZF and its OD status is proved using the library's native closure under unique first-order definitions from OD parameters. This does not assume an external list of all OD predicates.

By UCP take a limit μ and an interpretation g satisfying the entire union at μ. Define e(x) = g(h(x)). The signed elementary diagram and inequality constraints yield an actual internal injective elementary self-embedding e of (X,∈,A). For the full internal elementarity assertion, the signed instance of every internal formula code and every full assignment belongs to D, so the proof covers all model-owned formula numbers rather than just externally standard codes.

Write c = g(d). If e fixed every ordinal below λ, the cut constraint would give c ∈ μ; hence c would be an ordinal below μ. Since μ is a limit, take i < μ with c < i. The corresponding constraint then gives e(c) ∈ c, contradicting e(c) = c and foundation. Thus a moved ordinal below λ exists. Separation gives the set of all moved ordinals below λ; its least member is the critical point. The image is an ordinal by elementarity. Since A was arbitrary OD, this is precisely Definition 3.2.

## Formal verification

The final theorem is `UltraNative.question7_4_infinite_cardinal` in `../lean-ultraexacting-native/UltraexactingNativeODDiagram.lean`. The ambient assumption is `M.Models ZF`; λ is an initial ordinal and ω ≤ λ, ν is the successor of λ, X is its actual cumulative-rank set. No independent choice, external well-foundedness, standardness of internal ω, generic model, or equation of truth is assumed. The theorem derives that ω ∈ X from infinitude. Native formula codes, function graphs, rank recursion, OD and elementary embeddings are all the objects of the supplied set model.

Compare `UE_d` (ABGL's OD-predicate definition) and `UniformCP_d` (the definition above) in `UltraexactingNativeFamilies.lean`. See the native directory's README for the exact dependency and independent replay commands.
