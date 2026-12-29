# Karagila #7 — verified amorphous normal-measure family supplement

Base archive: [2b510b3](https://github.com/Infinilux/xiaoti-kuangzuo/commit/2b510b31904af935b19f103912245aa005b316b3), extracted from the main branch into this problem directory so that its `lean-yesmetazfc/lakefile.toml` still resolves the adjacent Karagila–Yuan package. Archive SHA-256: `b5e4f6971c5fafe6d1cf6edc6b40db0d3ee6cc1c46a3b0904e11c304c8c2c788`.

Copy [KM7AmorphousFamilySupplement.lean](KM7AmorphousFamilySupplement.lean) into the extracted `lean-yesmetazfc` directory. With Lean 4.36.0, run:
```sh
lake build
lake env lean --trust=0 -DwarningAsError=true KM7Verified.lean
lake env lean --trust=0 -DwarningAsError=true KM7AmorphousFamilySupplement.lean
```

Independent rebuild on 2026-12-29: 2120/2120 jobs succeeded. Both strict entry point checks succeeded. The supplement contains 526 lines, SHA-256 `549edec98d7cc977c9a9ef01e755320b7ddba8165a3bccee7dc3ae273a9203d5`. All eight printed theorem audits report only `propext`, `Classical.choice`, and `Quot.sound`; no added axioms or sorry dependencies.

## Scope
The new theorem `KM7.model_amorphousFamily` has sole premise `Consistent KY.Source`. It constructs an actual ZF model with a measurable cardinal carrying an internally amorphous family of normal measures, plus its internal cofinite-average normal measure. Ground-internal finite support bounds are established by generic evaluation and reflected via a member-full embedding, not external finite enumerations. The prior archive's normality, fusion, and symmetry arguments are credited and reused.

This does **not** prove that the family plus the average exhausts all normal measures, nor the DC/cocountable variant. Those remain separate open formalization obligations. In particular the original archive's conditional `K7.Tower.exactList` still needs actual floor projection/trace/classification hypotheses. This supplement is AI-assisted and is not peer review.

## Second supplement: actual finite-floor capture

[KM7FloorCaptureSupplement.lean](KM7FloorCaptureSupplement.lean), 434 lines, SHA-256 `17b917f994ed4b32bda8c380b2d3c34cee7b2015c275062b7d3d023e3f07b076`. The command `lake env lean --trust=0 -DwarningAsError=true KM7FloorCaptureSupplement.lean` passed on the same build. Eight printed axiom checks depend only on the standard axioms (no sorry or new axioms). Actual pointwise repair, dense ground-small seed, and bounded projected trace are proved; `K7.Native.Projection.actualFloorCapture` proves that each supported subset of an embedded set belongs to the actual floor and the trace of each supported normal measure on an embedded cardinal is a genuine normal measure in that floor. Remaining: assemble the common tower/cell signatures and prove Kaplan's exact ZFC-floor classification; DC version separate.

## Third supplement: exact set of all normal measures, relative to cited classification

[KM7AmorphousExactSupplement.lean](KM7AmorphousExactSupplement.lean), 861 lines, SHA-256 `fd8252d72155abf5f413e07e1567a6a18d3f1081d12422888268b81da03cbf55`. Copy all three supplements into the extracted archive directory, then check:
```sh
lake env lean --trust=0 -DwarningAsError=true -o .lake/build/lib/lean/KM7AmorphousFamilySupplement.olean KM7AmorphousFamilySupplement.lean
lake env lean --trust=0 -DwarningAsError=true -o .lake/build/lib/lean/KM7FloorCaptureSupplement.olean KM7FloorCaptureSupplement.lean
lake env lean --trust=0 -DwarningAsError=true KM7AmorphousExactSupplement.lean
```
All three commands passed on 2026-12-29. The third module prints 12 axiom audits, all standard `propext`, `Classical.choice`, `Quot.sound` only (or a subset). It constructs the actual cell orbit, common empty top, preserved named cells, concrete finite floors, common support comparison, entire measure-set classification via `exactListByKaplan`, and the first-order consistency statement `consistency_amorphous_from_classified_ground`.

**Boundary:** the complete symmetric-model deduction is verified conditional on the source's precise Kaplan upper classification on the prepared ZFC projected floors, encoded as `PreparedFloorClassification`. Not an axiom; an explicit theorem premise. The referenced results to discharge are Kaplan [Theorem 0.2(2)](https://arxiv.org/pdf/2507.20466v2) and preparation of a countable unique-normal-measure ground. In particular the initial Cohen factor, Hamkins gap forcing, and unique ground measure must not be silently omitted. This is not yet the unconditional measurable-cardinal relative-consistency theorem for the entire normal-measure set. The DC/co-small generalization remains open in Lean.

## Fourth supplement: internally countable/co-countable average

[KM7CountableAmorphous.lean](KM7CountableAmorphous.lean), 662 lines, SHA-256 `05c4de4bdbdca930ae8bc0bc98fc0698ed7f59f13e418c0a547b0d50e690b830`, main [3aa052d](https://github.com/Infinilux/xiaoti-kuangzuo/commit/3aa052d3fde69f845ec1ec971ba8d5689d51c016). Ten axiom audits, all standard only. Internal DC and countability give the ordinal-image lemma, countable union, cocountable averaging, normality and conditional exact-list theorem. The model and family hypotheses are explicit.

## Fifth supplement: actual countable-support model satisfies ZF+DC

[KM7CountableSupportDC.lean](KM7CountableSupportDC.lean), 852 lines, SHA-256 `7e90a9a45eb4767cbaadfd19dc9466c52e312f8650f3e8cd8701ced7b63232cb`, main [5d21339](https://github.com/Infinilux/xiaoti-kuangzuo/commit/5d213397bbe757b149a1f694c6cee14a98c396ac). Copy both new modules into the extracted package, then run:
```sh
lake env lean --trust=0 -DwarningAsError=true -o .lake/build/lib/lean/KM7CountableAmorphous.olean KM7CountableAmorphous.lean
lake env lean --trust=0 -DwarningAsError=true KM7CountableSupportDC.lean
```
Strict checks passed 2026-12-29. All ten printed audits standard only. `kaplanCountableBasis`, `kaplanOmegaClosed`, `countableCommonSupport`, `hsSequence`, `hsClosedUnderSequence` and `hsDC` derive actual internal sequence closure and DC using ground-internal selection of names, distributivity, internal ideal closure and a common support. `kaplanCountableHS_satisfiesZFDC` discharges closure for the actual Kaplan forcing; `kaplanCountableModel_from_prepared` constructs the resulting model from the countable prepared ZFC ground. No ambient Lean Nat sequence is used in place of the model's ω. **Remaining DC-specific gap:** construct the uncountable measure orbit and prove small/co-small classification on that model, plus actual upper floor classification. The entire bounty is not yet unconditionally verified.

## Sixth supplement: the actual uncountable normal-measure family in the DC model

[KM7CountableFamilySupplement.lean](KM7CountableFamilySupplement.lean), 1207 lines, SHA-256 `6d73a8780a6b8ce7edb238f590a83ec9d7a6c2575f69982505bf26c60fad4319`; main [569d034](https://github.com/Infinilux/xiaoti-kuangzuo/commit/569d034c39e2f8d651c451dbded57fc61f6beb55). Nine standard-only axiom audits. `countableReflect` uses actual sequence closure to reflect countability, not mere transitivity; `orbitCountableAmorphous` uses distributivity to preserve ground uncountability and internal countable support to get countable or cocountable subsets. Actual nice-name pool, generators, support-preserving swaps and normality of the traces are implemented and combined in `countableAmorphousFamily_from_prepared` with the cocountable-average normal measure. The per-letter ambient split law was initially explicit.

## Seventh supplement: discharge the DC per-letter split law

[KM7CountableFusion.lean](KM7CountableFusion.lean), 479 lines, SHA-256 `5ec6229ff3b4015c3371f4767287f75eb2db75c7b31395aefaf95a9b64d86184`; main [ff92dbd](https://github.com/Infinilux/xiaoti-kuangzuo/commit/ff92dbd572224b7f8a920a2d4d48590ab2e361b3). With all supplements copied into the extracted package, run:
```sh
lake env lean --trust=0 -DwarningAsError=true -o .lake/build/lib/lean/KM7CountableSupportDC.olean KM7CountableSupportDC.lean
lake env lean --trust=0 -DwarningAsError=true -o .lake/build/lib/lean/KM7CountableFamilySupplement.olean KM7CountableFamilySupplement.lean
lake env lean --trust=0 -DwarningAsError=true KM7CountableFusion.lean
```
Strict checks passed 2026-12-29. Five printed audits standard only. Generalized actual internal fusion to a label ordinal below every inaccessible stage, proved the Hartogs of ground ω is below all those stages, and discharged the per-letter split law. `KM7.model_countableAmorphousFamily` has sole premise `Consistent KY.Source`, giving a ZF+DC model of a measurable cardinal with an uncountable countable-or-cocountable family of normal measures and its average. **Not** yet exhaustiveness for all normal measures: the upper classification, appropriate floor preparation and countable floor/tower adaptation remain. The original ordinary-ZF exact classification is still conditional as above.

## Eighth supplement: exact DC classification relative to the remaining Kaplan input

[KM7CountableFloor.lean](KM7CountableFloor.lean), 695 lines, SHA-256 `988e8dc8ae987959dbe0105d834f280312cf656e0acbe06ee440ff65aaaa57a6`, main [f28dfac](https://github.com/Infinilux/xiaoti-kuangzuo/commit/f28dfac2dc2b9fb7ea0dc4bd432a9877b03967f6). Ten strict axiom audits, standard only. Constructs actual common countable-support floors and their bounded traces; the full result `consistency_countable_amorphous_from_classified_ground` expresses the exact first-order ZF+DC sentence that the entire normal-measure set is uncountable with every subset countable or cocountable. The sole external mathematical input at this stage is `PreparedCountableFloorClassification` in an actual prepared ground; no assumption classifying HS normal measures.

## Ninth supplement: reduce the projected classification to ground inclusion

[KM7KaplanGroundReduction.lean](KM7KaplanGroundReduction.lean), 820 lines, SHA-256 `a62ad60ffe7ded4c7e71c2782b4b04d5e850749b924070df1bc68cab9b715301`, main [6621fc9](https://github.com/Infinilux/xiaoti-kuangzuo/commit/6621fc9f42fadad202270b70b858c163b1a837f0). Eight strict standard-only audits. Actual generic total graph, normality selects a literal cell, ordinary bounded-alphabet fusion generates its normal measure, and maximality identifies the original measure. Both `countableClassification_of_groundExtension` and `finiteClassification_of_groundExtension` reduce the remaining classified-ground theorem to `PreparedGroundExtension`: every projected normal measure contains the designated embedded ground measure.

## Tenth supplement: Hamkins measure restriction via approximation

[KM7GroundTraceApproximation.lean](KM7GroundTraceApproximation.lean), 140 lines, SHA-256 `20f271ce42db14274cb428cc7e6580ef16d277944789e84b137d7b57db972b43`, main [e60ef36](https://github.com/Infinilux/xiaoti-kuangzuo/commit/e60ef364a325b22db6ca570a0cc9e18761f33c90). Three strict audits, standard only. `measureTraceSmall`, `normalTraceOfApproximation`, `normalExtendsUniqueGround` prove the normal-measure special case of [Hamkins, Theorem 10](https://arxiv.org/pdf/math/0307229v2): all ground-small fragments are ground point evaluations, hence approximation recovers the trace, and unique ground normality identifies it. **Remaining:** an actual countable prepared ground with unique normal measure and actual closure-point approximation for the relevant Cohen followed by Kaplan projected forcing (or the minimal L[U] restriction route in Kaplan Thm 0.4). These are not assumed proved.

Strict checked on Lean 4.36.0. After previous modules have been compiled to .olean, save and compile the latest modules with `lake env lean --trust=0 -DwarningAsError=true -o .lake/build/lib/lean/<module>.olean <module>.lean` in order KM7AmorphousExactSupplement, KM7CountableFusion, KM7CountableFloor, KM7KaplanGroundReduction, KM7GroundTraceApproximation. No new axiom or sorry dependency in the printed checks.

## Eleventh supplement: measured Jensen ground and actual small-forcing approximation

[KM7GroundPreparation.lean](KM7GroundPreparation.lean), 215 lines, SHA-256 `1b4ccde48c4f76bce5b71a64288a1e4cdc106d509c7db44625feb610d580a3b0`, main [e3b9ff8](https://github.com/Infinilux/xiaoti-kuangzuo/commit/e3b9ff880a5763193dbf2f6728b17f4e38a8ffc7). Three strict standard-only audits. Actual `measuredJensenGround` constructs the ZFC predicate-Jensen inner model with its normal-measure trace; does not assert uniqueness. `smallDecisionWitnessSet` and `smallForcingApproximation` prove countable small-forcing approximation by a ground countable set of witnesses to opposite decisions at every pair of conditions, exact forcing of the restricted trace and actual generics through competing conditions. Does not yet assert approximation after the countably closed second forcing. **Remaining:** canonical unique normal measure in the measured Jensen ground and the actual closure-point approximation theorem (Hamkins Lemma 13 or Mitchell's alternative). Copy file and run strict command as above after KM7GroundTraceApproximation.olean. The original negative wellordering and linear-ordering answers are unconditional; full amorphousness and DC exhaustiveness still conditional.

## Twelfth supplement: genuine iterable normal-measure Jensen levels

[KM7NormalIterableStage.lean](KM7NormalIterableStage.lean), 170 lines, SHA-256 `fe5f7e8eda731635e77b1a4c69616b1e3b4027c9700a84b1c18925eca9146716`, main [20fff3d](https://github.com/Infinilux/xiaoti-kuangzuo/commit/20fff3d2944c885af095d8ec0ba0dcaaa9b8d4b7). Four strict audits standard only. From a genuine normal measure, `measuredJensenStage` constructs its active Jensen stage with normality, tails, countable completeness and actual iteration histories; `measuredJensenCapturesPower` captures all internal subsets of the measurable; `measuredJensenPowerComparable` uses the existing Dodd–Jensen comparison lemma to compare both actual powersets by inclusion; `measuredJensenTraceSelf` identifies the full Jensen predicate hierarchy with that generated by its internal trace (Solovay's self-predicate assertion). **Comparability is not equality or uniqueness.** The class-sized Kunen canonicity theorem and two-stage closure point approximation remain outstanding. Check this file strictly after KM7GroundPreparation.olean.

## Thirteenth supplement: actual hereditary Jensen cutoff and coherent iterates

[KM7JensenSmallHull.lean](KM7JensenSmallHull.lean), 258 lines, SHA-256 `fdcddf88ff1a8c3b48a3b103619b992a76ed7d129c2f597d7da0e2df41604ee4`, main [b923e8d](https://github.com/Infinilux/xiaoti-kuangzuo/commit/b923e8d216951cafcafe607cab484f649df0d840). Five strict `--trust=0 -DwarningAsError=true` audits, standard only. `jensenSmallHullCapture` uses a genuine internal small elementary hull with the actual predicate and object fixed. `jensenHereditaryCut` identifies the actual regular-height Jensen level with the class intersected with the ambient hereditary-small sets. `jensenHereditaryLowClosed` proves all short functions of larger levels are captured and the whole active measure trace is constant. `measuredJensenClosedStage` constructs a suitable regular cardinal from the transitive closure of the real measure and measurable (no inaccessible parameter). `measuredJensenCoherentStages` proves the actual larger-level iterations share both the critical ordinal and the active measure at every ordinal iteration, via the closed-copy theorem. This removes the issue of comparing arbitrarily large stages at the same iteration index. It does not yet identify two distinct source measures or prove the full Kunen theorem. Compile after KM7NormalIterableStage.olean. Full exact normal measure classification still conditional.

## Fourteenth supplement: actual common iterate measure and equal measurable powersets

[KM7JensenCommonIterate.lean](KM7JensenCommonIterate.lean), 259 lines, SHA-256 `a7abe10301af759cf85f028427a4aa749795b279b88055f30c448dacdaa6d4c8`, main [b2f806e](https://github.com/Infinilux/xiaoti-kuangzuo/commit/b2f806ea8543dbf633bd7bae7a3f9c2cad68956a). Eight strict kernel audits, only standard Lean axioms. `measuredJensenCommonMeasureAndPower` proves from two genuine ambient normal measures on the same measurable that the two actual synchronized iterable seeds have the *same* target active measure, and the original Jensen classes have exactly the same subsets of the measurable. Larger-level comparisons at the fixed synchronization index preserve the seed traces; the actual Hartogs-bound enlargement and ordinal progress force the required inclusion in either direction; source memberships are pulled back through the actual iteration. No new uniqueness or choice axiom. **Remaining:** recovering the original measures from the common iterates via Kunen's high ordinal parameters and proving the appropriate forcing-extension trace restriction (or full gap approximation). Equality of powersets and of the target active measure does not itself prove equality of the two original normal measures. Strictly compile after KM7JensenSmallHull.olean.

## Fifteenth supplement: definable coherent class iteration map

[KM7JensenLegCoherence.lean](KM7JensenLegCoherence.lean), 223 lines, SHA-256 `336bd0ea99670fe9cfa4e312719ddb3fc114e4e31f85505246847837fb35c78d`, main [70ec097](https://github.com/Infinilux/xiaoti-kuangzuo/commit/70ec0978ca23630b9300a98112f8c2a9f16bbd3e). Six strict kernel audits, only standard axioms. Explicit internal `KmTimedLeg_d` graph includes the precise iteration ordinal, with actual existence and uniqueness. `coherentRootLegs` proves the two root arrows agree pointwise under the genuine low-closed initial-level copy (not merely equal critical points). `actualHereditaryContainer` chooses an arbitrarily suitable regular level containing the actual parameters. `KmClassArrow_d` is a first-order internally definable class graph; `measuredClassArrowExists` and `measuredClassArrowUnique` prove totality on the source Jensen class and single-valuedness independently of the regular cutoff selected. These are the class maps needed for Kunen's high fixed-parameter hull step. No assertion yet of enough common fixed high ordinals, source hull transfer, or uniqueness of the original measure. Strictly compile after KM7JensenCommonIterate.olean.
