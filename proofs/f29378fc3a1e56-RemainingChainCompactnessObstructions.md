# Choice-free necessary conditions for chain compactness; a restricted choice assumption

Research note for still-open Duncan–Karagila–Osinski [Question 3.3(1) and (3)](https://arxiv.org/html/2612.26418v1#S3). These are **partial reductions and obstructions**, not completed answers to either subquestion. In particular the complete candidate result about Q3.3(2) can coexist with these remaining questions.

Throughout we use the source's increasing-chain compactness semantics: a theory which is the increasing union of κ satisfiable theories has a model. Assume κ is an uncountable cardinal.

## 1. A uniform κ-complete ultrafilter from first-order-sized quantifier blocks

Assume L_{κω} is κ-chain compact. In a vocabulary with one unary predicate P and constants c_A for each A⊆κ, let p_A abbreviate P(c_A). Use the common theory consisting of p_κ, the Boolean algebra relations
    p_{κ minus A} ↔ ¬p_A,
    p_{A∩B} ↔ (p_A ∧ p_B),
and, for each ordinal δ<κ and each given sequence (A_i)_{i<δ} of subsets of κ, the clause
    (∧_{i<δ} p_{A_i}) → p_{∩_{i<δ} A_i}.
The empty intersection is interpreted as κ. These formulas lie in L_{κω}. At chain stage ξ<κ also require p_{κ minus γ} for all γ≤ξ. This means the tail {α<κ:γ≤α}. A one-point principal *Boolean valuation* at ξ satisfies every common clause and every tail clause of this stage: to represent the two truth values by P use a two-element domain and assign each c_A to the corresponding element. No uniform choice of witnesses is needed; each stage has this explicit model.

Compactness gives a model of the union. The set U={A⊆κ:p_A holds in that model}, obtained by Separation, is a κ-complete ultrafilter containing all tails by the stipulated clauses. It follows that cf(κ)=κ: otherwise take one shorter cofinal sequence in κ; the corresponding tails have empty intersection, contradicting κ-completeness. Every subset of κ of cardinality <κ is bounded by regularity, so U is uniform. The resulting κ is measurable in the ultrafilter sense in ZF. No elementarity or well-founded ultrapower is inferred from this argument, and no assumption of choice is made.

In particular a Q3.3(3) counterexample cannot have a κ that fails these regularity and ultrafilter conditions; the stronger infinitary compactness hypothesis implies the L_{κω} hypothesis by inclusion.

## 2. A bit-pattern obstruction

Under the same compactness hypothesis, there can be no surjection X→κ with X⊆P(λ) and λ<κ. Otherwise let f:X→κ be onto. Use Boolean atoms b_i for i<λ (realized, e.g., as unary predicates at a common constant). For every x⊆λ define the sentence χ_x saying the exact Boolean pattern is x: conjoin b_i for i∈x and ¬b_i otherwise. This is an allowed conjunction indexed by λ.

At all stages forbid χ_x for each x∉X. At stage ξ<κ additionally forbid χ_x for x∈X with f(x)<ξ. Every stage has a satisfying Boolean valuation from a member of f^{-1}{ξ}; existence for each ξ follows from surjectivity, not a choice of a sequence of such members. The union forbids every possible pattern, hence is unsatisfiable. This contradicts chain compactness. In ZF this conclusion is more informative than simply ruling out an injection κ→P(λ); it is explicitly a no-surjection statement.

The same idea gives a choice-free inverse-limit condition. Suppose a κ-long inverse system consists of nonempty sets X_α with supplied injections X_α→P(λ_α), λ_α<κ, and compatible transition maps. Give each level its own block of bits, rule out codes not representing an element of that level, and for every pair of levels forbid the pairs of codes inconsistent with the transition maps. Each clause involves at most two <κ-sized conjunctions and belongs to L_{κω}. At stage ξ constrain only the levels below ξ; any element of X_ξ projects to a coherent family at those levels and provides a model. Compactness of the union yields a valid code at each level and consistency between them all, hence a compatible thread. The coding injections must be provided as a family; this does not assert that ZF can independently select them for arbitrary inverse systems.

## 3. A narrower assumption than the usual application of DC

Consider the following linear-order principle LO: every strict linear order with no countably infinite descending sequence is well-founded. DC implies LO, but we do not assert here that LO is strictly weaker than DC, or the exact strength of LO.

Assuming LO, the implication in Q3.3(1) follows from L_{κκ} κ-chain compactness for uncountable κ. Fix a sufficiently high limit β>κ. Use the elementary diagram of (V_β,∈) with constants c_a for every a in that rank, a new ordinal constant d constrained below c_κ and increasingly above c_γ (γ<ξ) at stage ξ, and ordinal-naming formulas for all γ<κ as in the neighboring [Q3.4 note](FullyCriticalNotChainCompact.md). Instead of the well-foundedness quantifier, add an external unary sort O on the domain, a strict linear ordering of O and a function r from the whole domain into O. Require r(x)<r(y) if x E y for the membership relation E. A single countably quantified sentence asserts that O contains no infinite descending sequence. These sentences are in L_{κκ} because κ>ω. In the rank model V_β, take O=β (the ordinals in the rank) and use the actual ordinal rank of each element as r. Each initial theory is satisfiable by d=ξ.

Compactness yields a target where externally there is no descending ω-sequence in the O-order, by full infinitary semantics. LO therefore makes O a genuine well-order, which can be identified with an ordinal. The rank function now ensures E is genuinely well-founded: for every nonempty subset of the domain, choose a member with least ordinal rank, and it has no E-predecessor within that subset. Extensionality from the diagram and Mostowski collapse give a transitive target, and the original diagram and ordinal-naming constraints yield an elementary embedding with critical point κ. Vary β and restrict the maps to obtain fully criticality, just as in the source's diagram approach.

This proves a sufficient linear-order assumption for Q3.3(1) without assuming enough choice to recognize every binary relation as well-founded. It says nothing about whether this assumption is optimal, whether it is provably strictly weaker than DC, or whether the implication holds under ZF alone.

## Scope

These direct encodings use standard Boolean-valuation and elementary-diagram techniques. They should be considered constraints on future countermodel constructions, not claims of novel complete answers to any further numbered problem; neither Q3.3(1) nor Q3.3(3) is closed by them. No increment is made to the count of completed questions or complete subclass supplements.
