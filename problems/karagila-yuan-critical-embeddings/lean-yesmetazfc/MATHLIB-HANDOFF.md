# Q4.2 handoff at Mathlib commit 7b480a5

The two packages have independent syntax and types. The names below denote statement-level correspondences. They do not turn a YesMetaZFC proof term into a Mathlib declaration.

## Preparation can be done by an inner model

The mathematical content of [SourcePreparation](../lean/KYQ42Composition.lean) is available in this package as [prepareSource](KY/Prepared.lean). Its input is any model of ZFC with one measurable. It needs no countability assumption. Its output is another model, as allowed by the definition of SourcePreparation. A collapse extension preserving the original power set is unnecessary for this implication.

* Take any nonprincipal κ-complete ultrafilter U witnessing measurability. In the predicate Jensen model N = J[U], form its trace u on the internal power set of κ. This uses the predicate-cut operation at a level containing that power set. For an internal short family belonging to N, form the intersection by Separation in N. Compare with the outer measure-one intersection and use upward closure. See [traceMeasurable](KY/Inner.lean).
* The predicate u agrees with U on **all** objects of N. In fact every member of U is already a subset of κ. For each ordinal a, the internally computed level with predicate u maps to the corresponding outer level with predicate U. This follows from absoluteness of the level computation under the transitive inclusion, predicate congruence on the level and uniqueness. Thus N sees that every set belongs to J[u]. See [tracedUniverse](KY/Jensen.lean).
* In N let θ be the Hartogs number of κ. Apply the predicate subset hull bound to κ and θ, using that θ does not inject into κ. All subsets of κ lie in the θ-th level. Apply the level cardinal bound **with θ as the bounding cardinal**. This gives P(κ) ≤ θ. The Hartogs power theorem gives equality. The two substantial upstream lemmas are [ja_subsets_stable_l and ja_cardinal_bound_l](https://github.com/lanxinge/YesMetaZFC/blob/fdf328e5e071457225cbe981b98f7091b7e341b5/YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateCardinal.lean).
* Normalize in N at the same κ. [ready](KY/Ready.lean) obtains an externally countable prepared model and the actual internal graph θ → P(κ). All heights and cardinal comparisons in the preceding step are internal to N. This construction does not require the original model to be externally well-founded.

The names `SourcePreparation` and `PreparedForcing` in [relative_Con_of_preparation_forcing](../lean/KYQ42HenkinCompleteness.lean) are distinct obligations. In this package, the former step is complete. The latter remains open. A direct port would have to identify the two first-order theories or reproduce the inner-model argument in Mathlib.

## External filter

[`Order.ExternalF`](KY/Traces.lean) is the relative analogue of [PriorEastonForcingCodes.ExternalF](../lean/KYPriorEastonForcingCodes.lean). The trace predicate is M.mem p.val D. Conditions are the positive part of a ground-coded preorder with zero. The order is stronger-first. For every positive start, `externalThrough` gives a filter through that start. In `genericOfTrace`, a set dense below a condition p in the filter is enlarged by the incompatible conditions, using ground Separation. Directedness excludes a hit on that extra part.

For the product, [liftAfterTail](KY/SplitLift.lean) accepts any fixed high filter satisfying the section tests. [splitForcingIff](KY/SplitTransfer.lean) shows that testing just the resulting compatible head generics suffices for the full forcing assertion. The optional externally constructed tail does not imply ground ownership. The proper-transitive-ground realization in [KYPriorChosenNativeQ41](../lean/KYPriorChosenNativeQ41.lean) cannot be applied directly to an arbitrary countable Henkin model.

## Symmetric ZF and the remaining forcing task

[Guarded.Basis.zf](KY/Basis.lean) constructs the hereditary guard and proves ZF for the restricted quotient. Supply an internal set of condition automorphisms with identity, inverse, composition and a fixed top. Give a nonempty basis with common refinements and refinements under conjugation. Its support test on individual names must be readable by a formula in the name, zero, order relation and condition set. [EastonBasis](KY/EastonBasis.lean) now instantiates these data. The hereditary quantifier, symmetry of forcing, orbit hulls, bounded normalization for power sets and witness bounds for collection are proved here. No external well-foundedness of the ground is used.

[Guarded.symmetricUpper](KY/SymmetricTransfer.lean) now reduces the task to one instance of `ForcesOnBasis M constructionSentence` in each countable prepared ground. [Guarded.conditionAfterTail](KY/FromLift.lean) produces a condition below any starting point if the order splits and a tail meeting the section tests admits the lift geometry for compatible heads. The remaining `Geometry` input supplies a membership-full inclusion and the data listed in [Realization](KY/Assembly.lean). Both ZF proofs and elementarity are provided to that construction.

## Easton instance

[Product.build](KY/EastonGround.lean) constructs the ground system from any model of Prepared. Its stage set consists of all inaccessibles below κ admitting a club disjoint from the inaccessibles. The cuts are all regular cardinals up to κ. The local widths are the internal Hartogs numbers of the stages. The actual ground objects are a reverse-inclusion order, a set of automorphism graphs and a single tower relation for uniform block stabilizers. [Product.fromCon](KY/EastonGround.lean) supplies the resulting symmetric ZF models through any prescribed condition.

[Paper.gap](KY/EastonGround.lean) proves the identity seed is missing from the image stage set. The proof in [EastonSeed](KY/EastonSeed.lean) takes a ground trace of each internal club on the seed, then reflects the limit-point formula using the normal measure. [Product.upper](KY/EastonGround.lean) leaves one condition forcing the construction sentence on this particular system. The factorization, ground ownership of the tail and the realization data in the same extension still need proof.

## Alternative finite-fragment route

Use [PreparedRequests or semanticUpper](KY/Ready.lean) for the positive and negative conclusions together. For every finite list from ZF plus [constructionSentence](KY/Construction.lean), find a definable hereditary pool and a condition forcing the list. The semantic variant allows the presentation to depend on the countable prepared model. The residual construction needs the concrete symmetric system, the ZF schemes and the coherent restriction and orbit data in the same model. It does not ask for the final nonclosure or a derived ultrapower as inputs.

For the precise global formulation, [WholeGap](KY/Global.lean) quantifies over targets with a membership-full inclusion and an amenable map. [noClosedBelow](KY/Definable.lean) drops the restriction-graph input for any collapsed map defined by a pure formula with source parameters. It tests functions owned by the source of ordinal length below the internal Hartogs bound, with values individually in the target. This covers the shape of a definable constant-function diagonal. A concrete chart semantics must still identify the actual collapsed map with such a formula. No equivalence with the Mathlib sentence is assumed.
