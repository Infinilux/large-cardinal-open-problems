# Relative-consistency bridge: arbitrary countable grounds

## Exact target and first obstruction

Question 4.2 of [Karagila–Yuan, *Critical embeddings*, §4](https://arxiv.org/pdf/2401.02951v2#page=7)
asks whether having a cardinal with ultrapower embeddings but no closed
ultrapower embeddings has consistency strength above one measurable
cardinal. Here closed means under sequences of length below κ⁺. The
project's proposed hybrid would give the stronger upper bound
excluding all countably closed critical targets (not only ultrapower
targets). It does not need a converse or equiconsistency claim.

Starting from Con(ZFC + measurable), first-order completeness and
downward Löwenheim–Skolem give an externally countable model M, not a
model whose membership is externally well founded. This limitation
applies specifically to ZFC + measurable, not merely to arbitrary
binary relations: whenever the theory is satisfiable, add a fresh
constant c_n for each standard natural n and impose c_(n+1) ∈ c_n.
Any finite segment is satisfiable on the model's ordinary finite
ordinals, in reverse order. Compactness and downward Löwenheim–Skolem
in the expanded countable language give a countable model of the same
theory with an external infinite descending membership chain. Internal
Foundation only applies to sets *coded inside* the model, so is not
contradicted. There can be no edge-preserving map of that model's
membership into ambient ZFSet membership. This does not show that
there is no well-founded model, but it defeats a construction that
needs an arbitrary completeness/LS model to supply genuine ZFSet
codes.

This obstruction occurs before extensional collapse, at the interface
where the current concrete ground arena takes an actual transitive
collection of ambient ZFSet objects and recursively evaluates its
actual forcing names. Nor may one take the internally well-founded
ultrapower from an arbitrary M and externally collapse it into
ambient ZFSet. A parallel issue is treating the model's natural number
object as externally standard. The countability audit and the head
generic construction do not supply any of these properties.

## Valid reduction

1. Start with a countable first-order M of ZFC plus a measurable
   cardinal. Decode its forcing posets as types of internal condition
   codes. Internal bounded density is a statement about that same
   external type with the interpreted order; Rasiowa–Sikorski applies
   with no transitivity or external Foundation. The preparatory Lévy
   collapse can be taken by forcing over M (or combined into an
   iteration). Work with the resulting relational ground, not an
   ambient ZFSet model.
2. Construct the hybrid symmetric system, the normal ground
   ultrapower, and its generic tail by internal ZFC proofs. Its
   ultrapower, transitive collapse and κ-sequence arguments are
   interpreted *inside* the ground. In particular the tail-generic
   witness is a ground object that satisfies the internal
   meeting statement, not an assumed externally transitive structure.
3. For each **standard external** formula, interpret the symmetric
   forcing recursion on the ground's admitted-name codes and its
   interpreted atomic forcing predicates. Verify the six elementary
   atomic conditions in the module's Frame. Then form the generic
   quotient by forced equality, with membership induced by forced
   membership. The verified truth lemma below gives all ordinary
   first-order quantifiers and actual equality in this quotient, with
   no external recursion on sets or names.
4. To finish, prove in the internal forcing analysis that the relevant
   condition forces each standard ZF axiom/schema instance and the
   precise single first-order target sentence. The set-sized critical
   embedding and its target closure have standard first-order
   encodings via set-structure satisfaction. An ultrapower clause
   needs the exact normal-measure, ultrapower-coding and well-foundedness
   specification or its proved first-order equivalent. The project
   must prove the hybrid forcing analysis for that specification,
   including the preservation, lifting, U-choice and arbitrary
   critical embedding obstruction. Then ordinary soundness applied to
   the quotient model gives the relative consistency implication.
   There is no assumption here that the chosen M satisfies its own
   theory's consistency assertion.

Alternatively, it suffices to supply a finite-fragment forcing proof
translation: each finite package of target axioms together with the
target sentence can be proved satisfiable, using only finitely many
source axioms and the corresponding internal forcing/interpretation
proof. First-order compactness then assembles the target theory. Internal
reflection may provide rank cutoffs when needed, but cannot be used to
infer external transitivity.

## What the Lean module verifies

`KYSyntacticForcingModel.lean` defines the actual generic term quotient
and proves the truth lemma by induction on standard finite formulas.
Formula equality uses forced equality, membership is a well-defined
quotient relation, and existential witnesses range over all classes.
There are two generic-existence routes: covered countable dense codes,
or directly countable conditions and name codes. The latter proves
countability of the logical obligations by an injective natural-number
encoding of the syntax; it does not assume any of the model's internal
syntax is externally standard. The verified model-transfer theorem
takes forcing of individual formula/schema instances, not satisfaction
of the final model.

The verified ambient ZFSet forcing modules remain mathematically useful
for the internal arguments, but are not automatically theorems about
arbitrary relational grounds. The remaining bridge is to interpret the
actual ground forcing/name-code predicates in arbitrary models of the
source, prove the Frame laws there, and transport the concrete hybrid
forcing argument to the exact formal Q4.2 sentence. This module does
not prove those hypotheses or either complete Q4.1/Q4.2 theorem.

