# Lean formalization status

This directory formalizes the Q4.2 construction in
[UniformSupportConstruction.md](../paper/UniformSupportConstruction.md).
It does not attempt to formalize the whole paper.

## Paper prefix: verified coverage

| Item | What is checked | What is not claimed |
| --- | --- | --- |
| §2.2, Theorem 2.3 | `simplified_lift_of_native_split` proves the elementary lift, target end copy and all owned restrictions for a generic native split system with a target-owned factor graph. | Arbitrary forcing presentations have not yet been transported into this native inclusion-order representation. The factor graph must be owned by the target. This is not the more general iterated lifting theorem cited in the paper. |
| Theorem 2.5 | `KYOriginalSpectorOwned.spector_theorem_2_5_owned`: all four equivalences for every model-owned ultrafilter in an arbitrary model of ZF. | No well-foundedness or completeness assumption is used. |
| Corollary 2.6 | `KYCor26Complete.corollary_2_6_relative_consistency`: U-choice and failure of countable choice in one ZF model, with κ still measurable. | The verified small forcing is a single Add(α,α) stage below κ with finite row support, not the first Cohen model. |
| Theorem 2.7 | `KYOriginalRudinKeislerZF.theorem_2_7_owned`: the choice implication for an owned Rudin–Keisler map on any model ordinal, with model-owned least-fiber graphs. | No external well-foundedness or Choice inside the model is assumed. |
| Corollaries 2.8–2.9 | `KYOriginalRudinKeislerSeed`: from the function representing the κ-cut, its pushforward is the derived normal measure; the choice implication and the elementary factor are checked. | This module takes the original representative of κ via its exact cut; it does not independently derive such a representative from every external ultrapower presentation. |
| Theorem 3.1 | `KYOriginalSection3Complete.theorem_3_1_relative_consistency`: the single internal first-order sentence from one measurable cardinal, using the original Add(α,α) finite-row Easton construction. | The result is not limited to external standard-formula elementarity. |
| Remark 3.2 | `remark32_relative_consistency`: from consistency of ZFC plus a measurable cardinal, one symmetric ZF model has a rank-critical κ, DC below an ordinal λ with ω < λ < κ, and no measure on κ admits U-choice. | λ is selected from the prepared ground's inaccessible stages for the existential theorem. The local DC argument works for every regular floor in the stated range. |
| Theorem 3.3 | `KYOriginal33OriginalComplete.theorem_3_3_relative_consistency_original`: the exact first-order conclusion from one measurable cardinal. | Uses the original Add(α,α) Dedekind-finite-row argument; the alternative uniform-support endpoint remains available. |
| Q4.1/Q4.2 | See the precise endpoints and hypotheses below. | A conditional endpoint and a closed relative-consistency argument are not interchangeable. |

The exact §3 endpoints certify internal satisfaction in the same symmetric
model even when its natural numbers are externally nonstandard. They
construct native syntax and declaration sets, assignment pools, and truth
tables by internal recursion; compare the lifted tables on the actual
image assignments; then form the critical graph. The audit for both
endpoints reports only `propext`, `Classical.choice`, and `Quot.sound`.

Original Theorem 3.3 uses the same literal Add(α,α) finite-row Easton
symmetric model as Theorem 3.1.

- `ExactSystem.actual_successor_cardinal` and
  `ExactSystem.all_actual_active_stages_initial` prove, in that model,
  preservation of κ⁺ and of every active stage. The second result uses a
  least active floor, a short head, and an owned descent on the closed tail.
- `ExactSystem.owned_family_with_minima_and_reads` constructs the exact row
  incidence family, with a witness of every minimum β < α at active α.
- `original33_candidate_has_high_surjection` transfers this family on
  V_(κ+1) and derives a surjection from a subset of an image row onto an
  ordinal above the true κ⁺.
- `ExactSystem.actual_dedekind_image_cannot_cover` checks the original
  deciding-triple counting obstruction: a Dedekind-finite domain cannot
  cover the checked old κ⁺. The enumeration and counting are done in the
  ground model; no choice for the rows is postulated in the symmetric model.
- `ExactSystem.original_row_no_omega` proves that every literal source
  row set is Dedekind finite. A local transposition forces every value
  of a hypothetical ω-injection to lie on its finite support. An owned
  graph numbers the protected rows, and internal finite pigeonhole applies.
- `ExactSystem.negative_original_rank33` combines these results with
  the transfer of the source row test under arbitrary rank-critical
  candidates. Countable closure would make the image row Dedekind finite
  in the ambient symmetric model, contradicting the high-stage surjection.
- `theorem_3_3_relative_consistency_original` assembles both sides with
  the original lift at the checked κ, then proves the same internal
  first-order conclusion using the native truth-table witnesses. No
  alternate uniform-support model is used for this endpoint.

Corollary 2.6 is verified over an arbitrary internal ground measure U
on the given measurable κ (ground well-ordering is used in the selection
of names). In the literal small symmetric quotient, the extension of U
is exactly the filter generated by checked ground U-sets. The decided
partitions and the ground intersection argument establish the full
internal measure, including κ-completeness. For U-choice, one support
and one condition work on a checked old U-large set; the corresponding
single name bucket has an owned ordinal enumeration, with no choice
of enumerations for all supports in the symmetric model. The same
quotient has an infinite Dedekind-finite row set, so countable choice
fails. The closed first-order endpoint is checked in Lean 4.36.0 with
`--trust=0 -DwarningAsError=true` and only the standard Lean axioms.

Theorem 2.3's split-product construction is now checked without Easton
forcing or a ground ultrapower for a native-coded symmetric system.
The same given head and tail filters produce the target generic.
The product factor is a model-owned graph, not necessarily a union map.
The pullback of support subgroups gives an actual hereditary slicing
map on names. The atomic comparison constructs all four target-owned
dense decision sets and proves exact eventual equality after slicing.
The resulting elementary lift has an end copy inside the head symmetric
quotient, and every set-sized restriction is owned there. The represented
ground class map is required to have its bounded graph restrictions,
and the factor graph itself is required in the target. These are explicit
interfaces in `KYSimplifiedLiftNativeComplete`.

Remark 3.2 uses the original literal Add(α,α) Easton pool restricted to
active stages α > λ. Model-owned descending histories below λ⁺ have
lower bounds. The short row-key support base is λ-complete for every
regular infinite λ in scope: internal finite products and the least
bad infinite initial ordinal argument give all required ordinal
packings. The actual union uses least occurrences, and the subgroup
system is closed under conjugation.

In the prepared model the high factor above κ is unchanged by the
restriction. The proof reuses the same owned high filter and obtains
the paired projection and the source-supported interpretation of each
target name. The literal critical cut then gives a `NativeRankLift` at
the checked old κ in the same symmetric ZF model.

The ordinary extension uses the same filter. The symmetric model is
an end submodel of that extension, with the same interpretations of
checked names. Given a short ordinary function into a symmetric set,
ordinary Choice selects one ground child-name code at each index.
Each selected code is decided in the closed forcing; the full selection
graph belongs to the ground. Its names have a common short support,
so their evaluated graph belongs to the same symmetric model.
The model-theoretic proof then gives full-history DC below the checked
λ, and countable choice when ω < λ. At the checked κ the fresh-row
swap still excludes U-choice for every complete measure.

`KYGroundModel.Q42Composition.remark32_relative_consistency` chooses λ strictly
between ω and κ from an active inaccessible stage of the prepared
ground. It combines the above statements and internal Tarski
elementarity of the owned rank embedding into one pure first-order
conclusion. No choice principle is assumed inside the symmetric
quotient and no additional consistency assumption has been introduced.

The parameter-preserving theorem
`KYGroundModel.Q42Composition.remark32_at_regular_floor` instead starts with a
specified regular λ of the prepared ground, with ω < λ < κ. It proves the
open formula `remark32At` of the actual checked λ and κ in one symmetric ZF
model. The existential closure is definitionally the previous sentence.
This statement requires regularity of λ in the ground; it does not assert
a separate regularity-preservation result.

The verified Q4.2 entry point is unchanged.

## Q4.2: relative consistency

The entry point is
`KYGroundModel.Q42Composition.karagila_yuan_Q42_relative_consistency`
in [KYPortableQ42Complete.lean](KYPortableQ42Complete.lean). It proves
`SyntacticallyConsistent sourceTheory → SyntacticallyConsistent targetTheory`:
from consistency of ZFC with a measurable cardinal, it gives consistency
of ZF with the original sentence `PhiKY false`. In the same model of ZF,
one uncountable cardinal is critical for a global ultrapower, but no such
ultrapower at that cardinal has a relatively κ⁺-closed target.

The theorem uses neither an assumed transitive ground model nor an assumed
external forcing generic. The preparatory construction, literal Easton
factor and same-model comparison are part of the proof. With the pinned
Mathlib environment and Lean 4.36.0, check the dependency closure with
`lake env python /path/to/this/directory/check.py KYPortableQ42Complete`.
The endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`.

### Q4.2: checked arbitrary-model components

`KYQ42Theory`, `KYQ42Deduction`, and `KYQ42Composition` define the
source, prepared, and target theories, verify the standard-formula
translation and deduction soundness, and compose the relative
consistency reduction under explicit completeness, preparation, and
concrete forcing hypotheses.

`KYStandardGroundForcing`, `KYEastonStandardForcing`,
`KYStandardGroundDense`, and `KYStandardForcingReflection` handle fixed
standard formulas over arbitrary membership structures, without assuming
external well-foundedness. The finite-row modules give the exact
negative closure contradiction once the internally coded orbit is supplied.
`KYPriorNormalizeMeasure` and `KYQ42NativeMeasureBridge` normalize the
ordinary measurable-cardinal input for the proper transitive prior-ground
result. The collapse modules build the owned poset and prove its dense
domain, dense range, closure, and same-powerset measure transfer.

These components are combined with the concrete construction in the Q4.2 endpoint above.

| Paper step | Lean entry point | Scope |
| --- | --- | --- |
| Conditional rank endpoint | `KYActualQ41EndpointLineage.lean` (`actual_Q41_from_single_head`) | Same W and κ, actual internal ultrapower and its critical diagonal restriction, and no relatively countably closed target for any W-coded rank-critical map. Requires an external ordinary head generic and the stated measure/GCH context. Does not equate rank-segment nonclosure with global target nonclosure. |
| Conditional global endpoint | `KYActualGlobalQ41.lean` (`actual_Q41_global_from_single_head`), `KYActualGlobalUltrapowerNegative.lean` | The same W has a true whole-model ultrapower with critical point κ, and any actual internal ultrapower with critical point κ has no relatively countably closed transitive target. The negative proof constructs the candidate’s own set restriction. External head generic and ground measure/cardinal arithmetic remain explicit. |
| Global components | `KYPositiveGlobalOrdinalBuckets.lean`, `KYActualGlobalClosureObstruction.lean` | Whole-model internal ultrapower and its W-coded set restrictions; independently, a genuine global target cannot be closed when its critical restriction is W-coded. The obstruction uses a selected row graph of rank below j(κ). |
| §2 | `UniformSupportTail.lean` | Uniform block-kernel filter, pullback for the factored product, coding bound, and construction of an ordinal-enumerated generic filter |
| §2 | `KYElementaryLift.lean`, `KYAmenableLiftGraph.lean` | Elementary lift from ground forcing transfer, and amenable restriction graph given ground code admission |
| §3 | `UniformSupportChoice.lean` | Construction of a supported choice graph on a measure-large domain, given appropriate name/forcing inputs |
| §3 | `InternalLos.lean` | Łoś's theorem and diagonal elementarity for the quotient of **model-admitted** functions |
| §3 | `ActualNameBridge.lean`, `RealizationOperations.lean`, `InternalFactorCollapse.lean` | Actual HS graph output, closure operations on realized codes, and the derived-measure transitive collapse under explicit coding/lift inputs |
| §2 | `KYGroundUltrapowerCoding.lean` | Normal-measure seed and κ-sequence diagonal coding; internal powerset-subset coding in a germ quotient |
| §2 | `KYMahloStages.lean`, `KYNormalMeasureMahlo.lean`, `KYNormalizeMeasure.lean` | A measured κ has cofinal inaccessible non-Mahlo stages and is Mahlo; a Mahlo cut in the target excludes an active coordinate there |
| §2 | `KYGroundGermClosure.lean`, `KYMahloReflection.lean`, `KYActualCriticalCut.lean` | Actual normal-ultrapower collapse and sequence graphs below κ⁺; the literal κ coordinate is absent, and the coordinate sets split exactly at κ |
| §2 | `KYGroundTailDense.lean`, `KYGroundDirectTail.lean` | Ground ultrapower tail projection and exact dense-set enumeration under the stated cardinal bound; direct normal-diagonal closure for the reduced coordinate order |
| §2 | `KYActualGroundConditionCodes.lean`, `KYGroundConditionCut.lean`, `KYActualLiftedFactorization.lean`, `KYGroundMatchedTail.lean` | Literal ground and lifted condition codes, exact product splitting at the critical point, and actual tail order and genericity under the listed projection/coding hypotheses |
| §2 | `KYForcingContextTransport.lean`, `KYForcingContextReindex.lean` | Pure one-formula forcing transfer along an elementary ground map follows from matching exact context codes |
| §2 | `KYActualGroundRows.lean`, `KYActualRowActionTables.lean`, `KYActualRowActionFactor.lean`, `KYActualActionPresentation.lean` | Genuine Easton row permutations, literal transported action/support tables, and action equivariance for the exact head/tail factorization |
| §2 | `KYActualPosetCodes.lean`, `KYActualGroundModels.lean`, `KYActualAtomicParameters.lean`, `KYActualTopCodes.lean`, `KYActualGroundSize.lean`, `KYActualTypedFactor.lean` | Actual rank-coded source and target posets, pure ZF in the transitive collapse, exact transport of atomic parameters and top, and the ground cardinal bound |
| §2 | `KYActualForcingTransport.lean`, `KYActualForcingProduct.lean`, `KYActualHighProjection.lean` | All eleven context codes transport under the actual normal ultrapower. Actual product forcing preserves all formulas at the original condition with empty tail; the elementary lift still needs the actual joint generic |
| §2 | `KYActualHighOrder.lean`, `KYActualHighGeneric.lean` | For the same actual factor, constructs a tail filter meeting every dense set coded in the collapsed ultrapower |
| §2 | `KYActualSymmetricModels.lean`, `KYActualSameWAmenability.lean` | Conditional on ordinary head and product generics, both symmetric models satisfy ZF, the lift is elementary, the target values are in the source W, and its set restrictions have their graph in that W |
| §2 | `KYCanonicalNameConstruction.lean`, `KYNameImageActionTransport.lean`, `KYActualDiagonalAction.lean` | Canonical source-name coding and exact commuting of transported names and diagonal automorphisms with head and tail |
| §2 | `KYActualHeadSubsets.lean`, `KYActualProductSections.lean`, `KYChosenActualHeadLift.lean` | Chosen high filter precedes the external head generic; the actual product is generic, and the actual elementary lift and same-W graph need only that external head generic |
| §2 | `KYActualCheckImage.lean`, `KYActualSeedMeasure.lean`, `KYSeedNormality.lean`, `KYActualSeedMeasureLaws.lean`, `KYActualLiftCore.lean`, `KYSeedIndexedClosure.lean`, `KYActualSeedMeasureStrongLaws.lean` | Literal check-name image, the derived measure as an actual set in the original W, and its relative normal ultrafilter, nonprincipal and internal κ-completeness laws |
| §2 | `KYDerivedSeedSet.lean` | Internal Separation applied to the amenable graph constructs the seed-positive subset of the internal power set |
| §3 | `KYSeedUltrafilter.lean`, `KYSeedCountable.lean` | Relative complement decisions and internal countable completeness of the seed set from elementarity |
| §3 | `GroundChoiceAtomic.lean`, `GroundLosChoice.lean` | Ground-coded choice and the resulting Łoś theorem on the exact W |
| §3 | `KYFactorZFSetBridge.lean`, `KYSetRestriction.lean` | Internal ultrapower’s transitive elementary target in the actual ZF-set universe and elementary restriction to a domain set |
| §3 | `RankBuckets.lean` | Smallness of bounded rank pools and extraction of a uniform rank bound from the actual family graph name |
| §3 | `ChoiceFormulas.lean`, `ChoicePool.lean` | Choice code predicates from atomic forcing, with a small child-closed pool constructed explicitly |
| §3 | `KYBoundedUltrapower.lean`, `KYCodedPositive.lean`, `KYSetRecursion.lean`, `KYInternalHierarchy.lean`, `KYCodedPositiveZF.lean` | Actual W-coded quotient and diagonal restriction graph, with local Mostowski recursion, rank domain and witness-family formation derived from W’s ZF |
| §3 | `KYWCodeOperations.lean`, `KYWFamilyFormation.lean` | Internal graph, subset and fiber-graph formation derived from W satisfying ZF |
| §3 | `KYActualPositive.lean`, `KYPositiveMathlibEmbedding.lean` | Positive elementary ultrapower and critical rank restriction for the actual W from the normalized internal seed and coded-witness inputs, in the same Mathlib embedding language and rank domain as the obstruction |
| §3 | `KYInternalCriticalPoint.lean` | Critical point of internal ultrapower under the explicitly coded κ-completeness, normality and admitted-graph conditions |
| §3 | `GroundChoiceSequences.lean`, `GroundActualChoice.lean`, `ActualLosBridge.lean` | Countable sequence as an actual W object, ground-admitted choice witnesses, and conversion to model-internal Łoś |
| §4 | `KYLocalCohen.lean`, `KYEastonCohen.lean`, `KYRankGraph.lean` | Cardinal-bounded partial bits, Easton support, and transposition contradiction with explicit forcing-semantics inputs; choice graph rank bound |
| §2 | `KYEastonTailClosure.lean`, `KYTailedNames.lean` | Actual Easton directed unions and generic filter; tail interpretation of genuine forcing names; dependent product decomposition in `KYEastonFactorization.lean` |
| §3 | `SupportLosBridge.lean` | Derive internal Łoś from uniform supported-name choice under the explicit paper interfaces |
| §4 | `KYCohenNames.lean`, `KYCohenNoChoice.lean` | Actual Cohen row names and W-internal nonexistence of a choice graph, under ground name admission and the ordinary forcing genericity obligations |
| §5 | `KYNestedImageNames.lean`, `KYConcreteGuardedGraph.lean`, `KYHighRow.lean`, `KYOrdinalAdmission.lean`, `KYConcreteCriticalObstruction.lean` | Actual graph computation discharges the translated branch; critical movement yields a high row; the check name follows from ground rank closure |
| §5 | `KYConcreteRankNoClosure.lean`, `KYConcreteFinalAssembly.lean`, `KYConcreteHighCoordinate.lean`, `KYImageValueNames.lean` | Same-model assembly of concrete Cohen nonclosure, high-coordinate extraction, and exact forcing comprehension of a witness name, with stated graph semantics and ground-admission hypotheses |
| §5 | `KYAtomicNestedImage.lean`, `KYConcreteAtomicGraph.lean` | Bounded atomic construction of high-value names |
| §5 | `KYGroundOrbitReplacement.lean`, `KYGroundOrbitAdmission.lean`, `KYGroundNatCheckTable.lean` | Ground Separation and Replacement collect the exact orbit-sequence code from one uniform defining formula |
| §5 | `KYGroundGuardTables.lean`, `KYGroundAtomicOrbit.lean`, `KYGroundAtomicBounds.lean` | One common transitive ground bound and exact ground orbit-sequence construction from bounded membership tables |
| Foundation | `KYGroundAtomicTable.lean` | Ground construction of bounded forcing tables from first-order local rule presentations, with exactness for ordinary atomic forcing |
| §5 | `KYGroundAtomicRuleOrbit.lean`, `KYConcreteGroundAtomicCodes.lean` | Actual canonical ground codes yield the obstruction with no assumed forcing-table or orbit-sequence-name admission |
| Foundation | `KYGroundRulePresentation.lean`, `KYGroundAtomicRowFormula.lean`, `KYGroundAtomicDefinability.lean` | A uniform pure membership formula for ordinary equality and membership forcing in the actual coded ground, from exact ground condition and order codes |
| §5 | `KYCanonicalGraphs.lean`, `KYCanonicalRankInputs.lean` | Actual global Cohen family and canonical selectors, rank bounds and translated tail agreement |
| §5 | `KYFinalRankSemantics.lean`, `KYFinalRankFormulas.lean`, `KYFinalRankNoClosure.lean`, `KYFinalRankTail.lean`, `KYFinalRankOrbit.lean` | Actual rank and graph language, high-coordinate elementarity, and nonclosure from the supported orbit sequence |
| §5 | `UniformNameGluing.lean`, `HighCoordinateObstruction.lean`, `TailElementaryTransfer.lean` | Name restriction and orbit union, high-coordinate obstruction, and first-order transfer, with the tail formula supplied by `MembershipTailFormula.lean` |
| §5 | `KYForcingNames.lean`, `KYActualNameGluing.lean` | Recursive valuation of extensional forcing names, transitivity of HS evaluations, and actual-name gluing |
| Foundation | `KYGroundModel.lean` | Ground-admitted HS evaluation class and five basic internal ZF axioms under the specified ground code operations |
| Foundation | `KYSeparation.lean`, `KYLosForcingBridge.lean`, `KYPowerSets.lean` | Separation for each formula, internal infinity and power set, from stated ground code operations |
| Foundation | `KYMembershipLanguage.lean` | Full syntax and truth translation for the pure membership language, constructing actual Mathlib elementary embeddings |
| Foundation | `KYHeadGeneric.lean`, `KYGroundModelCountabilityAudit.lean` | Head generic for externally countable dense codes, with no inference from countable first-order models to transitive grounds |
| Foundation | `KYGroundCodeDischarge.lean` | Several ground-code operations from transitive ground ZF and precise definability/decoder hypotheses |
| Foundation | `KYCanonicalDecodeDomain.lean`, `KYBoundedGroundRecursion.lean` | Internal decoder-domain formula and bounded table recursion under exact local definitions |
| Foundation | `KYCanonicalDecoder.lean` | Rank-recursive decoder with exact root entry equation and faithful syntax |
| Foundation | `KYGroundRank.lean` | Ground rank closure derived from the same pure transitive ground ZF via internal Replacement and rank graph absoluteness |
| Foundation | `KYGroundDescendants.lean`, `KYGroundHSFormula.lean` | Internal first-order descriptions of descendant names and hereditary symmetry from precise ground action and decoder data |
| Foundation | `KYZFSchemas.lean`, `KYZFModel.lean` | Same actual W satisfies every sentence in the specified ZF presentation when the ground-admission and genericity contract is met |
| Foundation | `KYReplacement.lean` | Replacement using the ground-admitted image name constructed from a small witness pool and its support orbit |
| Foundation | `KYAtomicForcing.lean`, `KYFirstOrderForcing.lean`, `KYDescendantNames.lean` | Truth and symmetry on an admitted name pool; small hereditary descendant closure and name comprehension |
| Foundation | `KYGroundCheckNames.lean`, `KYGroundNameAction.lean`, `KYGroundActionAdmission.lean` | Internal construction of arbitrary ground check-name codes and translated canonical names; `KYGroundSelectorRows.lean` forms each selector row from coded condition bits |
| Foundation | `KYUniformGroundHS.lean`, `KYGroundForcingDefinability.lean`, `KYGroundForcingCuts.lean` | Exact pure ground formulas for admitted hereditarily symmetric names and full forcing; derives the Separation input |
| Q4.2 | `KYSyntacticForcingModel.lean` | Countable term-quotient bridge with no external well-foundedness or transitivity; concrete forcing frame and target sentence remain to be instantiated |
| Foundation | `KYGroundGenericity.lean`, `KYGroundBasicCodes.lean`, `KYGroundPowerCandidates.lean`, `KYConcreteGroundZF.lean`, `KYConcreteGroundOmega.lean` | Ground genericity implies the forcing truth obligations; ZF derives the Check, Pairing, Union, Power Set and Separation inputs |
| Foundation | `KYGroundRankedCollection.lean`, `KYGroundReplacementInput.lean`, `KYConcreteGroundModelComplete.lean` | Actual ground rank bounds and image-name construction for Replacement; the symmetric model satisfies ZF from exact ground data and ordinary ground genericity |
| §5 | `KYConcreteGroundAtomicIncidence.lean`, `KYGroundConcreteGuardAction.lean` | Obstruction from ordinary bit incidence; group guard-action tables built from exact coded context |
| §5 | `KYConcreteNegativeFromGround.lean`, `KYLiteralSelectedBits.lean`, `KYGroundPartialImages.lean` | Actual negative endpoint helper and selected true-bit incidence from literal Easton condition codes |
| Q4.2 | `KYTarskiCertificate.lean`, `KYCriticalSentenceParts.lean` | A pure certificate checking all formulas at once, and pure rank-critical/countable-closure clauses; not the full consistency reduction |
| §3 | `KYWActualLiftCodes.lean` | Internal identity graph, standard natural indices, and actual graph-application codes from the elementary lift core |
| §5 | `KYLiteralGroundRows.lean`, `KYGroundPairedImages.lean`, `KYLiteralGroundBlocks.lean`, `KYLiteralGlobalFamily.lean` | Concrete Cohen rows, blocks, global-family name, active-stage set and selected incidence from the literal ground poset |
| §3 | `KYWBaseClosure.lean`, `KYPositiveFromLiftCore.lean` | Derives the positive ultrapower helper from the lift core and concrete choice/generic obligations, using the same W’s ZF |
| §5 | `KYLiteralGroundSourceInputs.lean`, `KYLiteralNegativeEndpoint.lean` | W-coded rank-critical embeddings in the literal model have no relatively countably closed transitive target; derives the high coordinate instead of assuming it |
| Q4.2 | `KYTarskiFormation.lean`, `KYAmbientGenericBoundary.lean`, `KYActualGenericScope.lean` | Internal truth-table formation over admitted syntax; an atomless head generic is not an element meeting all dense sets in the same ambient universe |
| §3 | `KYSemanticBucketChoice.lean`, `KYGroundSequenceFromFormula.lean`, `KYGroundBucketEnumeration.lean`, `KYActualSupportRanges.lean`, `KYActualBucketChoice.lean`, `KYPositiveOrdinalBuckets.lean` | Actual wellordered support buckets yield internal U-choice without ambient forcing tables; the checked positive endpoint derives the actual critical ultrapower from the lift core and ground ordinal labels |
| §5 | `KYActualSourceNegative.lean`, `KYActualSourceCriticalKernel.lean` | Excludes all W-coded rank-critical embeddings with relatively countably closed transitive target in the same literal source model |
| Q4.2 | `KYTarskiSyntaxBook.lean`, `KYUltrapowerSentence.lean`, `KYUltrapowerChoiceSentence.lean` | Internal syntax declarations and exact normal-measure, bounded quotient, collapse, and choice witness clauses; not the complete consistency interpretation |
| Relative ground | `KYPriorGroundUltrapower.lean`, `KYGroundRelationRecursion.lean` | Genuine set-coded functions in a supplied prior transitive ZF+Choice model support Łoś and diagonal elementarity; internal rank tables certify external well-foundedness for a bounded ground relation. This does not obtain a transitive model from mere consistency. |
| §3 | `KYPositiveLineage.lean`, `KYPositiveOrdinalBucketsLineage.lean`, `KYGroundAbsoluteWellOrders.lean`, `KYPositiveGroundChoice.lean` | Keeps the exact constant-diagonal ultrapower lineage and proper ultrafilter laws; derives ordinal labels from the prior ground’s internal well-orders |
| Relative ground | `KYGroundUltraWF.lean`, `KYGroundOmegaIteration.lean`, `KYActualBoundedGroundUltrapower.lean`, `KYActualPriorGroundCollapse.lean` | For a supplied prior transitive ground, internal completeness rules out admitted descents and certifies a true collapsed relative ultrapower. Does not supply the prior transitive ground or the forcing relative-consistency step. |
| Relative ground | `KYPriorEastonAssembly.lean`, `KYPriorEastonAction.lean`, `KYPositiveGlobalGroundChoice.lean`, `KYGlobalCandidateUltrapower.lean` | Actual native relative stage/pool formation and row action closure; portable W choice and the exact measure of any candidate without U-choice or normality assumptions |
| Relative ground | `KYPriorEastonForcingCodes.lean`, `KYPriorEastonActionOrder.lean`, `KYPriorEastonSupport.lean` | The concrete native relative poset, exact external-filter interface and transport of the literal order, row action and support incidence |
| Relative ground | `KYPriorOrdinalTail.lean`, `KYPriorOrdinalSeedClasses.lean`, `KYPriorLiteralSeed.lean` | Internal normal-measure computation of the literal seed κ and fixation below κ in a prior-ground ultrapower, including externally countable grounds |
| Relative ground | `KYPriorGenericTransport.lean`, `KYPriorNativeGeneric.lean` | Given an external head filter meeting the prior ground’s coded dense traces, transports the actual genericity and proves the prior-coded symmetric W satisfies ZF under the supplied exact action/support structure. No existence or ambient uncountability is assumed as a conclusion. |
| Q4.2 | `KYGlobalUltrapowerSentence.lean` | Pure whole-model candidate and definable range/closure interface with arbitrary W index set and internal Hartogs κ as closure bound; native chart realization and relative consistency are separate. |
| Relative ground | `KYPriorTargetTraces.lean`, `KYPriorCriticalAbsence.lean`, `KYPriorLiteralRegular.lean`, `KYPriorHeadCode.lean`, `KYPriorHeadCondition.lean`, `KYPriorOriginalConditionFixed.lean`, `KYPriorConditionAlgebra.lean`, `KYActualPriorFactor.lean` | Actual prior traces and small enumerations; literal κ is regular and is not an active target stage, and the actual lifted condition order is the original head times its literal high factor. |
| Relative ground | `KYPriorCollapseInPrior.lean`, `KYPriorProductGeneric.lean` | Every actual relative collapse value is prior-owned. Given an exact literal split, a source head filter and prior-owned high filter with their relative genericity, the product meets all lifted dense traces. |
| Relative ground | `KYPriorOrdinalShift.lean`, `KYPriorInternalInjection.lean`, `KYPriorEastonRowProduct.lean`, `KYPriorEastonTransposition.lean`, `KYPriorEastonTwoEntries.lean`, `KYPriorEastonFresh.lean`, `KYPriorEastonOpposingBits.lean` | Internal smallness, sparse row composition and native fresh-row/column and opposing-bit arguments; the local compatible-union interface is still explicit. |
| Q4.2 | `KYGlobalChartComparison.lean`, `KYGlobalChartFormation.lean`, `KYGlobalMeasureChoice.lean`, `KYGlobalSequenceBridge.lean`, `KYGlobalMeasureAlignment.lean`, `KYGlobalNativeCharts.lean` | Internal chart formation for a genuine ambient collapse, comparison of charts, exact relational choice from transitive collapse, and conversion of Hartogs-bounded closure into the countable obstruction. |
| Relative ground | `KYActualPriorProductGeneric.lean`, `KYPriorRelativeSeedCore.lean` | Given the external head filter and prior-coded high generic, the actual split yields exact product genericity. For exact relative presentations and amenability, actual check names evaluate to their ground image and the measure is derived inside the original W. |
| Relative ground | `KYPositiveGlobalLiteralOrdinal.lean`, `KYPositiveGlobalLiteralOrdinalBuckets.lean` | The positive whole-model ultrapower accepts a literal internally measured ordinal, without identifying it with an ambient initial (or externally uncountable) cardinal. |
| Relative ground | `KYPriorEastonAtomicRows.lean`, `KYPriorEastonRowAdmission.lean`, `KYPriorEastonFamilyAdmission.lean`, `KYGroundOrdinalPacking.lean`, `KYPriorEastonFiniteJoin.lean` | Actual prior-owned Cohen row and family names, atomic opposing writes, internal finite packing and compatible-union lemmas. |
| Q4.2 | `KYGlobalTypedMeasure.lean`, `KYGlobalCollapseFromPure.lean`, `KYActualGlobalPureSentence.lean` | Reconstructs actual typed collapse from the pure candidate, and the conditional native W realizes the single global pure membership sentence Φ. Does not construct a generic or prove relative consistency. |
| Relative ground | `KYPriorEastonConditions.lean`, `KYPriorEastonRows.lean`, `KYPriorEastonStages.lean`, `KYPriorEastonTransport.lean` | Internal ordinal/cardinal descriptions and the actual prior/target forcing and sparse-row code pools, with exact code transport along the prior-ground collapse |
| Relative ground | `KYPriorEastonGroup.lean`, `KYPriorEastonGroupAction.lean`, `KYPriorEastonPresentation.lean`, `KYPriorEastonPairedPresentation.lean` | Actual native sparse row group, order-preserving action, normal block stabilizers, and native symmetric W satisfying ZF from the external head generic. |
| Relative ground | `KYPriorEastonActualNoChoice.lean`, `KYPriorEastonTruthContext.lean`, `KYPriorEastonNativeNoChoice.lean` | Genuine no-choice conclusion for the native local family using ground-relative genericity, forcing truth and actual coherent two-bit condition extensions. |
| Relative ground | `KYPriorGroundUltrapowerAmenable.lean`, `KYPriorNameTransportTable.lean`, `KYPriorTailSlice.lean`, `KYActualPriorTailSlice.lean` | Exact prior-owned graph of the ground ultrapower map on an admitted set, exact descendant-name image table, and internal recursion realizing a tail slice from a prior-owned condition projection. This does not yet prove amenability of the lifted embedding. |
| Relative ground | `KYPriorSequenceCover.lean`, `KYPriorHighFamilySupport.lean`, `KYPriorHighTailUnion.lean`, `KYPriorFunctionSpaceCover.lean` | Prior-coded sequences with an internal index cover enter the lifted target. For the actual high-tail union, internal regularity bounds support; target-local smallness reduces to the internal cardinal union law. The native high-tail dense candidates have an exact prior-owned cover by the internal function space. |
| Relative ground | `KYPriorGlobalPositive.lean`, `KYPriorInternalUltrapowerRestriction.lean` | Proper-ground positive endpoint with the paired lift and amenability supplied; any actual candidate internal ultrapower admits an exact collapse restriction on a W-owned set with an admitted rank bound. |
| Relative lift | `KYPriorEastonFactoredPresentation.lean`, `KYPriorEastonFactoredModels.lean`, `KYPriorEastonNativeDiagonal.lean` | The literal prior ultrapower transports all eleven forcing parameters. Given an external head generic and a prior-owned generic trace for the target high tail, both actual symmetric models satisfy ZF and the actual lifted map is elementary. The native group homomorphism acts diagonally on the exact factor. |
| Relative lift | `KYPriorImageGraphCompose.lean`, `KYPriorOwnedAmenability.lean`, `KYPriorGlobalOwnedProjection.lean` | Exact prior-owned sliced code table, same-W restriction graphs from literal transported action and projection, and whole-model positive endpoint with amenability derived. |
| High generic | `KYPriorDenseDescent.lean`, `KYPriorDenseGeneric.lean`, `KYPriorHighTailSquare.lean` | Internal descending recursion and extraction of an actual prior-owned generic from the enumerated dense sets and prefix-closure hypothesis. For short target-coded families the actual high union needs only the internal ordinal-square injection at each active high stage. |
| Relative negative | `KYPriorGlobalRank.lean`, `KYPriorGlobalSemantic.lean`, `KYPriorSelectorTail.lean`, `KYPriorSelectorOrbit.lean` | Actual selectors and their ground-owned root table produce one admitted orbit name. The native translated selectors agree above their support and the rank bound uses the internal inaccessible ordinal, not external uncountability. |
| High generic | `KYPriorNativeSquare.lean`, `KYPriorActualTailGeneric.lean`, `KYPriorGCHTailNoSquare.lean` | Exact internal cardinal square on every infinite prior initial ordinal. The prior-owned high generic follows from actual internal GCH and an internal injection from the head condition pool into κ; the literal injection follows from intrinsic inaccessibility in `KYPriorEastonConditionSize.lean`. Prefixes of ordinal length below κ⁺ retain their original descending order even when their domain exceeds κ. |
| Relative negative | `KYPriorMeasuredCofinality.lean`, `KYPriorMeasuredNegative.lean` | Actual active stages cofinal below the measured ordinal, with a same-native-W row obstruction against every admitted rank-critical restriction graph. `KYPriorActualGlobalNegative.lean` derives those graphs from each genuine whole-model candidate without assuming set amenability or U-choice. |
| Q4.2 | `KYPriorCriticalCardinal.lean`, `KYPriorPureGlobalSentence.lean` | The literal least moved ordinal of a true global embedding is internally an uncountable cardinal. The exact pure Φ realization accepts arbitrary proper head presentations and genuine native positive/negative witnesses, not an ambient cardinal. `KYPriorActualQ41Global.lean` joins the positive and universal negative in the same W, and `KYPriorActualQ41Pure.lean` gives the actual pure sentence from that construction. |
| Native entry | `KYPriorChosenNativeQ41.lean`, `KYPriorSourceInaccessible.lean` | From an actual normal measure and internal GCH at its literal index, chooses the forcing system and condition pool. Given the ordinary external head generic for that pool, realizes both full semantic conclusions and pure Φ in the same W. Intrinsic inaccessibility and the prior-owned high generic are both derived. |
| Q4.2 | `KYCriticalTargetSentence.lean`, `KYTarskiElementarity.lean`, `KYTarskiAssignmentBook.lean`, `KYTarskiCodebook.lean` | Pure rank-segment sentence, with genuine full Tarski elementarity. This is not the paper’s global consistency interpretation. |
| §6 | `KYMeasurePreservation.lean`, `KYClosedDecision.lean`, `KYCollapsePoset.lean` | κ-completeness preservation criteria, closure and short-sequence decisions, and concrete Lévy collapse forcing |

In particular, a quotient over all ambient Lean functions would not
establish the internal ultrapower in §3. The proper prior-ground forcing now has an actual native group, a
relative symmetric ZF model from the external head filter, and
the literal split of its image forcing. From a supplied prior-owned high generic trace, the actual factored models
and their elementary lift are constructed. The native whole-model ultrapower and full global obstruction are
assembled in the same W. The relative internal GCH construction supplies
the actual high trace from the prior ground, using the exact native
condition-pool size and high-prefix lower bounds.
The earlier ambient-source conditional theorem does not assert a head
filter exists over every dense set of the ambient ZFSet universe.
Even a proper transitive-ground theorem would not alone give the
syntactic relative consistency from ordinary Con without further work.

Use Lean 4.36.0 and Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
Compile `KYLocalCohen` before `KYEastonCohen` and
`UniformNameGluing` before `HighCoordinateObstruction`, with the
olean output directory on `LEAN_PATH`. Other imports are shown in each source.
The source checks use `--trust=0 -DwarningAsError=true`.

To check the directory from the pinned Mathlib checkout, run
`lake env python /absolute/path/to/check.py`. The script builds in a
temporary directory and uses strict flags for every Lean file.

### Q4.2: completeness and the native atomic forcing stage

`KYQ42HenkinCompleteness` proves `satisfiable_of_syntacticCon` directly
for this repository's first-order deduction system. For the exact
one-measurable source theory it produces a countable model from
syntactic consistency, without assuming external well-foundedness or
transitivity. The verified endpoint
`relative_Con_of_preparation_forcing` still takes the concrete source
preparation and prepared forcing as inputs.

The native Easton atomic frame now uses internal descendant bounds and
internal recursion on names. The original ranked hereditary-symmetry
guard is preserved when passing to an admitted child name. Neither fact
asserts that every ZF schema or the final pure target sentence is forced.
The additional code for the finite-row obstruction builds the internal
restriction graph and an orbit-domain root; the full forcing evaluation
of the orbit name remains distinct from these steps.

The exact Q4.2 relative-consistency upper bound is **not complete**:
the preparatory forcing must yield local GCH while preserving the
measured cardinal, and the actual symmetric forcing must produce the
positive and negative conclusions in the same model over an arbitrary
countable prepared ground.

### Q4.2: internal well-order types and finite-row names

`KYSyntacticInternalOrderType` constructs the ordinal and its ordered
comparison graph inside an arbitrary first-order ZF model, using
internal Foundation, Separation, and Replacement. It does not use
external well-foundedness. In
`KYSyntacticCardinalPreservationInternal` the order-type premise is now
discharged: if an end extension adds no subsets of the measured
ordinal and the old shorter squares inject into it by ground-owned
maps, the extension cannot create a new shorter bijection to the old
cardinal. The preparatory forcing still has to establish these inputs.

`KYFiniteOrbitNameGuard` and `KYFiniteOrbitEvaluation` check the actual
hereditary-symmetry guard of the finite-row orbit root and its evaluation
in the ordinary generic quotient, from the stated root-label and atomic
code hypotheses. This is not yet the full symmetric-model obstruction
or the forced target sentence. The exact Q4.2 relative consistency
statement remains unfinished.

### Q4.2: preparatory collapse and internal orbit construction

`KYPriorCollapseNoNewSubsets.evaluated_subset_owned_native` proves that
the literal preparatory collapse adds no subsets of κ in the supplied
transitive-ground presentation. The proof decides every membership bit
with a ground-coded descending history and obtains the actual old
subset by Separation. This is not the corresponding arbitrary-model
forcing theorem. `KYSyntacticMeasurePreservation` supplies the distinct
arbitrary-model preservation direction: in a ZF end extension with no
new subsets of κ and its square, the ground's same normal complete
measure is still normal and complete. The proof recovers internally
coded short families via their old incidence graphs.

The portable name-move and orbit modules construct the actual
hereditarily symmetric orbit and its value in one generic quotient,
under the explicit native action and canonical-selector inputs.
`KYFiniteOrbitReplacement` assembles the bounded orbit by Replacement
inside that model and derives the exact negative conclusion from the
stated selector, cofinality, and bounded-tail facts. The remaining
literal Easton inputs, positive construction and overall Q4.2 relative
consistency endpoint are not asserted here.

### Q4.2: actual internal histories, check names, and seed factors

`KYSyntacticInternalHistory.internal_formula_history_recursion` gives
a model-owned history for a finite-formula recursive rule in an arbitrary
ZF model. The step rule's totality remains explicit. The four
`KYPortableCheck*` modules construct and evaluate actual check names
in the same ordinary generic quotient without an external well-founded
ground. `KYPortableSliceRootEval` similarly reads arbitrary labelled
admitted roots. These statements do not construct the entire forcing
extension from the source theory.

`KYSyntacticMeasuredSquare` constructs a ground-owned injection
κ×κ → κ from the model's own complete nonprincipal measure.
`KYSyntacticMeasuredPreservation` therefore preserves the very same
normal measure from no-new-subsets at κ alone in a ZF end extension.
`KYSyntacticSuccessorSmallness` extracts old injections d → κ below the
old successor cardinal directly from the source formulas. For the
actual preparatory collapse, proving no-new-subsets at κ in arbitrary
models remains a separate obligation.

`KYSyntacticSeedMeasure` and `KYSyntacticSeedFactor` prove the
same-model derived measure and exact seed factor relations from an
actual elementary lift with the stated internal restriction graph.
`KYPortableSelectorOrbitNegative` connects the actual orbit construction
to the exact negative clause with the stated literal source inputs.
Neither the positive lift and its restriction graph nor the complete
relative-consistency conclusion is asserted by these modules.

### Q4.2: prepared-theory obligations in arbitrary models

`KYPortableNormalizeMeasure.source_models_normal` derives an actual
normal measure at the same measurable κ from the exact source theory
in any first-order model. `KYSyntacticCollapseReady` builds and
internally well-orders the literal collapse conditions, and proves the
required closure for model-owned descending histories. The ordinary
check-name quotient preserves P(κ) by the checked decision/trace
argument of `KYSyntacticCollapseCheckedPowerset`, conditional on
the ordinary generic, its native code/ground-dense meeting interfaces,
and the explicit target-model/embedding inputs.

`KYSyntacticSuccessorPreservation` proves that the old κ⁺ stays κ⁺
when no subsets of κ are added. `KYSyntacticCollapseBijection`
recovers the exact `normalGCHSentence` from an actual generic
surjection onto P(κ), under the stated end-extension and no-new-subset
conditions. Establishing the ordinary extension and its surjection
from the constructed native frame is distinct from that implication.

The new slice and forcing modules build the actual internal
P(κ)-restriction graph from a model-owned slice table and verify
Foundation and Extensionality for the native ranked forcing names.
The literal slice table and full lifted construction, as well as the
whole Q4.2 relative-consistency statement, are not claimed here.

### Q4.2: one ordinary preparatory quotient; only Replacement remains there

The actual internal κ⁺ is now constructed by Hartogs rather than
supplied. The literal preparatory condition set has both dense domain
and dense range, and the same ordinary generic yields an actual
surjection of the old κ⁺ onto the unchanged P(κ). The internal generic
uses the real singleton action/name system and is chosen to meet all
old dense sets. From the same quotient's ZF proof, Choice follows from
the old well-order of constituent names by taking least preimages.

The exact interface
`sourcePreparation_of_ordinary_replacement` now reduces preparation
from the original one-measurable source to forcing the standard
Replacement schemas in this literal ordinary frame. This reduction
uses verified Extensionality, Foundation, Empty Set, Pairing, Union,
Infinity, Power Set and all standard Separation instances in that
frame. It does not assume these eight axioms as additional model
inputs. The missing Replacement construction and the distinct main
symmetric construction still prevent a complete Q4.2 result.

### Q4.2: completed preparatory transfer; literal symmetric quotient

`KYSyntacticNativeZF` now proves every ZF axiom in the native hereditary-symmetry quotient under the stated actual condition-action and support interfaces. `KYPortableNativeActualZF` supplies the required name-rank bound from the source ZF itself. It can use an already given generic that meets the source-owned dense sets, or produce such a generic for a countable source; it does not assume that the quotient satisfies ZF. `KYPortableOrdinaryReplacement` specializes the Replacement construction to the preliminary trivial action and instantiates it with the same internal rank bound. `KYPortableQ42Prepared.sourcePreparation` is now proved for every countable model of the source theory, with no assumption that the source is externally well-founded. `relative_Con_of_prepared_forcing` leaves only the separate main symmetric-forcing transfer as an input.

`KYSyntacticLiteralEastonStagePacks` constructs the literal condition pool and proves the required sparse extensions and compatible unions using the actual strongly inaccessible stage bounds. `KYPortableCohenOrbitNegative` proves the literal same-model no-successor-closure implication with its stated group, orbit and arbitrary candidate-ultrapower inputs. `KYPortableTailEventual` compares the genuine recursive atoms of the same head generic and its literal product with the chosen tail, under the explicitly stated tail-decision and atom-interpretation inputs.

`KYPortableExactQ42Target` combines the positive witness and the universal negative clause on the same cardinal, in a single model, in the existing sentence `PhiKY false`. The inputs to this final combination have not yet all been supplied. In particular, this batch does **not** prove the unconditional relative-consistency implication in Q4.2.

### Q4.2: actual ground ultrapower and proof clauses

`KYPortableGroundUltraCollapse` constructs the genuine internally coded normal ground ultrapower as a transitive subclass of the same arbitrary ground model. The bounded charts are self-contained internally well-founded extensional relations, and their owned Mostowski maps are coherent. The map is elementary for every standard first-order formula; no external well-foundedness or Choice in the eventual symmetric quotient is assumed.

`KYSyntacticLiteralEastonSystem` constructs the literal source conditions, permutations, action, and support incidence from the stated stage geometry. `KYPortableCohenCandidateNegative` removes the extra embedding and range assumptions from the negative candidate: they follow for *any* candidate satisfying the original pure `globalCriticalUltrapowerAt` formula. Its forcing-side hypotheses are still explicit.

`KYPortableSameHeadAmenable` supplies the elementary quotient lift and an actual owned graph on bounded sets for the exact same head generic, given the displayed literal context, condition-image, and action/projection hypotheses. `KYPortableTailTargetEquality` derives the paired name comparison from target-owned genericity. The tail generic and GCH enumeration constructions give separate checked interfaces for the actual tail comparison. `KYPortableBucketSequence` constructs the entire source bucket sequence on the internal naturals. `KYPortableBucketChoice` proves the pure U-choice clause whenever those buckets have the displayed internal cover and enumeration properties.

The remaining task is to instantiate the outstanding main-forcing data and derive both precise clauses in the very same symmetric model. These modules do not assert the final relative-consistency implication.

### Q4.2: internal omega buckets, actual high-tail closure, and factor geometry

`KYPortableBucketNativeChoice` proves the exact `choiceAt` sentence in the same actual symmetric model, by the original uniform-block-support proof. It constructs the family of buckets on the model's internal omega and the actual ordinal enumeration of each bucket. It does not assume Choice in the symmetric extension.

`KYPortableSameHeadNativeSystemDiagonal` proves the literal group-action projection needed for the lift, using the source group's actual bounded supports. `KYPortableTailQuotientEnd` makes the sliced target an end substructure of the same source quotient. `KYPortableDerivedFactor` uses an owned image graph of the lift to prove internal well-foundedness of every bounded derived ultrapower chart, and `KYPortablePositiveCertificate` assembles the pure positive candidate prerequisites when the measure and its U-choice clause are supplied.

`KYPortableActualChartSeed` identifies the actual normal identity seed with the old measurable, and `KYPortableTailShortRanges` proves genuine ownership of histories of length below the source successor cardinal. `KYPortableActualHighClosure` constructs the actual union lower bound of a target-owned high-tail descending history using the literal stage-size and cutoff clauses. The exact stage, successor, and regular cutoff tables, and the source/target comparison at the measured cardinal, are separately verified.

These are still components of the main forcing argument. The final literal factorization, high generic over the actual target, and assembly of the positive and negative clauses are not asserted complete here.

### Q4.2: exact Easton factor and genuine target genericity

`KYPortableActualLiteralFactorGeometry` proves the literal union order factorization, with the old head forcing and the actual high pool, from the explicit old/target geometry. `KYPortableChartLiteralMahlo` verifies in the actual normal ultrapower that the literal measurable is Mahlo and is not an active coordinate. `KYPortableActualSameHeadHigh` constructs the model-owned high filter from the original prepared data and proves that the same old head filter and this high filter meet the target product dense sets. The source condition pool has the required model-owned size bound; neither a closure axiom nor a separate high generic is supplied.

`KYPortableActualProductGeneric` proves literal ordinary target genericity and every internal dense read on the specified product. `KYPortableReindexedRootReader` and `KYPortableActualTargetSlice` give exact root reads and actual hereditary symmetry of the target-name slices. The lifted seed cut and the exact positive witness in the same symmetric model are verified with their displayed paired-lift data. `KYSyntacticActualSourceCandidateNegative` proves the original universal negative clause in the literal source quotient, and `KYPortableActualSourceTarget` combines the two original clauses at the same checked cardinal.

The remaining work is to pass the single concrete factor, generic and atomic comparisons to the paired lift and close the final relative-consistency theorem. The unchecked remainder is not claimed as a theorem in this batch.
