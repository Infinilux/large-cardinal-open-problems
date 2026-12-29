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
