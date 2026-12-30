# Basic Cohen model: internal choiceless argument

Tachtsis, *On Free Ultrafilters on ω with Well-Orderable Bases in ZF*, JSL, [DOI 10.1017/jsl.2024.71](https://doi.org/10.1017/jsl.2024.71), Remark 5.27(3), printed p. 1592, asks whether MA(ℵ₀) fails in the Basic Cohen model. The construction also covers its complete-Boolean-algebra variant (Tachtsis, MLQ 2021, [DOI 10.1002/malq.202000031](https://doi.org/10.1002/malq.202000031), Problem 3.17(3)). The complete paper proof is [here](../paper/BasicCohenMartinAxiom.md).

This package establishes both internal implications in arbitrary actual models of ZF, without assuming internal Choice:
* `CohenFiniteCodes` proves that finite sets of internal reals admit separating finite prefixes and that the space of finite prefix tests is internally countable.
* `CohenPoset` constructs the actual finite-partial-function coloring poset, the least ordinal code, and proves internal ccc and σ-centeredness.
* `CohenFailure` constructs an internal countable family of all cylinder/color dense sets and proves it has no meeting filter.
* `CohenRegularOpen` constructs the actual regular-open Boolean completion as a set of downsets, with arbitrary meets and joins, distributivity, and complements.
* `CohenCompletion` proves the positive Boolean algebra is internally ccc and σ-centered, constructs the lifted countable dense family, and proves it has no meeting filter.
* `CohenCompleteBASentence` closes the stronger first-order ZF proof.

The principal endpoints are `cohenbridge_derives_ZF : Derives ZF cohenBridgeSentence` (ordinary MA) and `cohenbabridge_derives_ZF : Derives ZF cohenBABridgeSentence` (complete Boolean algebra). Their precise premise is the existence of an actual set of reals meeting every finite binary cylinder infinitely often, with no subset whose two colors both meet every cylinder. Their conclusions are genuine internal ccc, σ-centered counterexamples to MA with at most countably many dense sets, not an abstract externally indexed surrogate. Internally finite choice is proved/used only for finite families; the host Lean classical axioms do not assume internal AC. 

The [external forcing argument](../lean/README.md) proves the premise for the Basic Cohen rows using the standard already-established symmetric-model and forcing truth/symmetry results. This is not a claim of an end-to-end formalization of the forcing metatheory or a new proof of its existence theorem. The stronger complete-Boolean-algebra result is part of the same construction, not a separate new-question count.

Use Lean 4.36.0 and the pinned YesMetaZFC revision:
```sh
lake update
lake build
for f in CohenFiniteCodes CohenPoset CohenFailure CohenRegularOpen CohenCompletion CohenCompleteBASentence; do
  lake env lean --trust=0 -DwarningAsError=true "$f.lean"
done
```
