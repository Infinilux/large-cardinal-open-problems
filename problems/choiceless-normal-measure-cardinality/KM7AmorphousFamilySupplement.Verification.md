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
