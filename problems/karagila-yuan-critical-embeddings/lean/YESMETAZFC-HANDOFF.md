# Karagila–Yuan: Mathlib / YesMetaZFC handoff

The Mathlib implementation lives here on `Infinilux/xiaoti-kuangzuo` main. It uses Lean 4.36.0 and Mathlib v4.36.0, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The two libraries need not be merged. This handoff is a statement-level interface, not a request to port finished modules.

## Exact target

The upper bound sought for Q4.2 is syntactic relative consistency:
`Con(ZFC + there is a measurable cardinal) → Con(ZF + Φ)`.
Here Φ is the claim that some κ admits a critical ultrapower embedding but does not admit a closed ultrapower embedding in the sense of the question. Our rank-segment formalization proves a different, stronger-at-the-segment-level obstruction: no W-coded elementary embedding of the relevant rank segment, fixing every ordinal below κ and moving κ, has a transitive target that is even relatively countably closed in W. Do not identify this rank-segment result automatically with global nonclosure in the paper: show the constructed sequence lies below the necessary rank cutoff, or reproduce the argument directly in the global target. See [Critical embeddings, §§2.3–4](https://arxiv.org/html/2401.02951v2#S4). The formal statement should identify the positive embedding as the constant-function diagonal of the *same model's* set-coded ultrapower, not just an arbitrary elementary embedding.

## Checked components to reuse at the statement level

- `KYActualForcingProduct.lean`, `KYActualSymmetricModels.lean`: exact full first-order forcing transport across the concrete typed product, paired evaluated symmetric ZF models, and their elementary lift, conditional on ordinary relative generics.
- `KYActualHighGeneric.lean`, `KYActualProductSections.lean`: choice of the tail generic before the external head generic, and the actual product genericity when a head generic is supplied.
- `KYActualSameWAmenability.lean`: the graph of any set restriction of the lift belongs to the same source W. The target values also lie in the source W.
- `KYActualSeedMeasure.lean`, `KYActualSeedMeasureStrongLaws.lean`: derive the internal U from κ∈j(A), with actual nonprincipality, internal κ-completeness and normality.
- `KYLiteralNegativeEndpoint.lean`, `KYActualSourceNegative.lean`: no relative countable closure for any critical elementary graph coded in the same W, with the high coordinate and the contradictory sequence constructed rather than supplied.
- `KYActualBucketChoice.lean`, `KYPositiveOrdinalBuckets.lean`: U-choice and the rank-critical ultrapower construction, using actual supported buckets and their individual ground-coded ordinal enumerations rather than an ambient choice table.
- `KYSyntacticForcingModel.lean`: term quotient and truth lemma usable over arbitrary externally countable *coded forcing frames*, not requiring an external well-founded name recursion. Its atomic hypotheses must still be proved for the actual internal model construction.
- `KYTarskiFormation.lean`, `KYTarskiSyntaxBook.lean`, `KYUltrapowerSentence.lean`: internal truth-table and syntax machinery and the pure-membership positive witness kernel. Check exact quantifier domains, bounded closure, and full elementarity when matching the top-level sentence.

## What not to treat as closed

The current literal Mathlib construction uses ambient `ZFSet` for the source code universe, but a head filter meeting every dense set of that same universe cannot exist there for the actual atomless forcing. It is an external/relative input. See `KYActualGenericScope.lean`. A separate construction over an actually supplied transitive model is useful, but the existence of a countable transitive model does not follow from mere consistency.

A useful division is to keep the concrete Mathlib calculations and have YesMetaZFC target the exact internal or syntactic forcing bridge. In an arbitrary countable model of ZFC + measurable, internal forcing names and ordinals need not be externally well-founded. The reusable goal is therefore a uniform translation of each required target formula, including pure standard clauses expressing the *model's internal* full syntax, and a derivation that the relevant condition forces the ZF schemas and Φ. The countable term model can then be used without assuming a transitive collapse of the original model. An equivalent externally verified Boolean-valued or finite-fragment syntactic proof is also acceptable, but the exact relative-consistency implication has not been proved by the current Mathlib modules.

## Agreed division and executable entry points

The Mathlib main project owns the concrete Easton system, symmetric ZF models, elementary lift and same-model positive/negative assembly. Its checked endpoint is `KaragilaYuan.GroundUltrapower.Actual.PosetPresentation.actual_Q41_from_single_head` in `KYActualQ41EndpointLineage.lean`. It is a theorem for the *literal rank-segment formulation* conditional on the supplied source measure, `2^κ = κ⁺`, and `gF : OrdinaryGeneric actualSource F`. It constructs the tail and exact product genericity from this one input; gives the same W and κ for both clauses; and preserves the positive witness’s actual internal-ultrapower lineage. A rank-bound bridge to the paper’s global negative clause is separate.

The YesMetaZFC side owns the consistency lower bound, the syntactic or model-theoretic relative consistency transfer, external head generic existence, and independent proof audit. These are intended signatures, not available theorems:

1. **Relative head generic.** Given an externally countable prior ground model and its internally coded Easton poset, construct an external nonempty upward-closed and downward-directed F meeting every dense set coded by that model. Match the semantics of `OrdinaryGeneric` without requiring that F itself belong to the ground. A transitive-model-only theorem is an intermediate lemma.
2. **Upper bound.** `Con(ZFC + a measurable cardinal) → Con(ZF + Φ_KY)`, where Φ_KY expresses the paper's original global ultrapower and closure. Can use a syntactic forcing derivation or a model interpretation through `KYSyntacticForcingModel`; neither an externally well-founded input model nor the conclusion may be an extra axiom. Discharge the preliminary κ⁺-closed collapse and its preservation obligations if starting without `2^κ = κ⁺`.
3. **Lower bound (separate).** Check `Con(ZF + Φ_KY) → Con(ZFC + a measurable cardinal)`. The upper bound alone answers the paper's question about being higher than one measurable. Do not label it equiconsistency without the reverse implication.
4. **Audit.** Follow the same κ, W, U and diagonal graph through the endpoint; distinguish metatheoretic Choice from W's internal axioms; check that representatives are W-owned and that the negative quantifier is not silently reduced to normal ultrapowers. Check the rank-to-global bridge and the external-generics hypotheses separately.

Build with Lean 4.36.0, `--trust=0 -DwarningAsError=true`. No `sorry`, `admit`, or axiomatized core conclusions; audit checked entry points with `#print axioms`. Keep the engineering separate unless both sides later agree on a precise interface.

## Whole-model Mathlib endpoint

`KaragilaYuan.GroundUltrapower.Actual.PosetPresentation.actual_Q41_global_from_single_head` in `KYActualGlobalQ41.lean` is the endpoint to audit first. Unlike the old rank theorem, it produces the entire global diagonal of the actual W-admitted ultrapower, and rules out global countable closure for a candidate indexed by any W set and its own W ultrafilter. The candidate need not carry a separately assumed W-coded restriction or U-choice. The contradiction uses the specific low-rank selected-row graph, and therefore excludes the global closure required in the paper. It still requires an external head generic, ambient ground normal measure, and `2^κ = κ⁺`. A nonvacuous external realization and syntactic consistency are separate obligations.

### Prior-ground head-filter handoff

The proper-ground filter input now has an exact Lean type:
`KYGroundModel.PriorEastonForcingCodes.ExternalF C Q F`, in `KYPriorEastonForcingCodes.lean`.

Here C is the actual transitive coded ground, Q is its actual literal Easton condition-set code, and F is an external filter on the type `Typed Q.val` with extension by reverse inclusion. Its `meet` field quantifies over actual D in C for which the trace `{ p : Typed Q.val | code p ∈ D.val }` is dense, not over all external dense sets. `externalF_ground_traces` proves the equivalence with the explicit trace form. The head generic's own graph need not be in C. A proof on arbitrary first-order, possibly externally ill-founded grounds should transport the analogous internally interpreted formula instead of using this transitive code representation as an implicit hypothesis.

In this same relative implementation, `collapse_ordinalIdentitySeed` and `relativeJ_fixes_below` identify the true `[id]` seed with the literal internal κ and fix its lower ordinals by prior-model-coded functions and the internal normal measure. They do not assume that κ is uncountable in the metatheory.

### Exact product and optional lower-bound route

The proper-ground theorem `actual_prior_factor` in `KYActualPriorFactor.lean` gives the literal same-ground head × actual lifted high order. The entry point `actual_native_product_externalF` in `KYActualPriorProductGeneric.lean` uses that actual split, not an independent assumed splitting isomorphism. Its inputs include the external head filter F and an actual target-high generic J with a prior-ground trace code. The project still has to construct the latter from the internal normal-measure/cardinal-arithmetic setup; the requested external existence theorem is about the head F, not a simultaneous assertion that independent arbitrary filters are generic for the product.

For the optional lower bound, the useful first subgoal is `Φ_KY ⟹ there is a nonprincipal κ-complete internal measure on an uncountable κ`. If starting from an arbitrary internal ultrapower witness, use the representative of literal κ and its κ-valued truncation; for actual subsets X⊆κ the measure is the exact internal trace of κ∈j(X). The second, forcing-independent subgoal is the uniformly interpreted predicate hierarchy L[U]. Use the restricted measure U∩L[U], not the claim that ambient U itself belongs to L[U]. Replacement bounds the hierarchy stages at which the U-elements that belong to the hierarchy first occur; a later definability step produces the restriction. It inherits nonprincipality and κ-completeness on the inner model's actual subsets and sequences. [Jech, chapter 21, “Measurability of ℵ₁ in ZF”](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/21-large_cardinals_and_forcing.pdf#page=16) records the mathematics. This is a proof plan, not a formalized lower bound: the uniform interpretation of the hierarchy and ZFC axiom instances must still be checked.

### Pure global target now has a checked semantic endpoint

Use the closed pure-membership formula `KYGroundModel.GlobalUltrapowerSentence.PhiKY false` in `KYGlobalUltrapowerSentence.lean`. Its negative part ranges over arbitrary W-owned index sets and proper ultrafilters and tests global closure below the internal successor of κ. The theorem `actual_Q41_realizes_PhiKY_from_single_head` in `KYActualGlobalPureSentence.lean` verifies realization of that exact sentence for the already checked conditional actual W. The native and pure witnesses are compared through exact, internally formed bounded-chart codes with provable compatibility and through the actual global range. Neither this theorem nor the word “actual” implies a generic exists in the same ambient universe. The open interface for Q4.2 remains the transfer from the source theory to the realization of this specified sentence, without a countable transitive model premise.

## Proper-ground interface

The actual relative Mathlib endpoint is now split from the ambient-source
prototype. The Lean entry point for the *pure membership-language* target on
an arbitrary concrete head presentation is
`KYGroundModel.PriorPureGlobal.presented_PhiKY` in
`KYPriorPureGlobalSentence.lean`. Its negative input
`NativeNoClosed A.codeGround.arena A.chain F κ` quantifies every genuine
candidate with the same literal critical ordinal and does not assume normality,
countable completeness, any candidate's U-choice, or prior ownership of
the candidate target. It suffices to show that each such target is not closed
under all W-owned countable graphs; the full below-Hartogs negative conclusion
then follows. The entry point derives that κ is an uncountable initial ordinal
inside W from actual critical movement; this is not an ambient countability
assertion.

The positive theorem
`KYGroundModel.PriorEastonPresentation.prior_actual_easton_global_positive`
constructs the whole-model internal ultrapower in the genuine actual head W
from its ordinary external head filter and a genuine prior-owned high trace.
The high-tail filter is now constructed from internal GCH-at-κ, an internal
condition-pool injection into κ, and the native model data by
`KYGroundModel.PriorDenseDescent.actual_prior_owned_high_generic_of_GCH`.
Neither the high filter nor the exact dense enumeration is then an input.
The size injection is proved on actual prior-owned graphs by
`KYPriorEastonConditionSize.actual_prior_easton_conditions_inject`.
`prior_actual_Q41_realizes_PhiKY` combines the actual positive and
universal negative conclusions in one W, with no candidate U-choice
or imported graph-admission assumptions. No ambient cardinal
transport is used. These are theorems on actual prior transitive models,
not an interpretation in arbitrary models supplied by Con. An application to
nonstandard models, or a different formal relative-consistency proof, still
requires the separately assigned syntactic transfer and preparation.

### Single entry point for a proper transitive ground

`KYGroundModel.PriorEastonPresentation.exists_chosen_native_Q41_setup`
in `KYPriorChosenNativeQ41.lean` is the recommended proper-ground
interface. Supply actual prior ZF with internal well-ordering, its
literal ordinal κ and ω<κ, its actual normal measure, and its local
GCH witnesses (its κ⁺, its P(κ), and the internal bijection). The result
chooses the actual forcing system and its exact condition pool, including
the empty top. For every filter on that chosen pool satisfying
`NativeQ41HeadGeneric` (exactly `ExternalF` relative to the coded
prior dense sets), `realizeFromHead` produces the two whole-model
semantic conclusions and a single pure `PhiKY false` witness on
literally the same W. No inaccessible, high filter, coding, or
embedding data are additional inputs.

For an actually countable transitive **set** model, the existing Rasiowa–
Sikorski construction `KYHeadGeneric.head_generic_over_countable_transitive_carrier`
and `KYPriorNativeGeneric.externalF_of_literal_head` can be used at the head
interface. That is a stronger model input than ordinary `Con` and is
not a substitute for the syntactic Q4.2 transfer.
