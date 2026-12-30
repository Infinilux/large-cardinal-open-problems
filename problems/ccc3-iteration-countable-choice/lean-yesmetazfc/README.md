# Bromham–Karagila Question 5.3: countable choice is necessary

Source: C. Bromham and A. Karagila, *Comments on Choiceless Chain Conditions*, [arXiv:2608.26230v2, §5, Question 5.3](https://arxiv.org/html/2608.26230v2#S5), accepted revision 18 November 2026. The question asks if choice is needed in general for preservation of CCC₃ by two-step iteration. This package proves the necessary direction in the [paper proof](../paper/CCC3IterabilityCountableChoice.md), giving an explicit counterexample in every model of ZF without ACω. It **does not yet formalize the ACω sufficiency for arbitrary forcing or the entire exact-fragment classification of Question 5.4**.

An atomic forcing P consists of ω and one greatest element ω itself, with distinct natural atoms incompatible. Q is the constant second-stage forcing of all finite subsets of one internal set X, ordered by reverse inclusion. Both are proved internally CCC₃. The two-step iteration uses the canonical section presentation of legal names for Q-conditions. Specifically, a section s is a subset of ω×X with each row finite. Under atom n its value is the finite set s_n={a:(n,a)∈s}; under the top, all rows are possible. This section representation follows from the standard forcing interpretation at principal atomic generics (the extension by P is the ground model): every legal name has a set-coded section by Replacement and forcing definability, and conversely each section s is represented by the name { (check a,n) : (n,a)∈s }. With the source §2 convention that every universally legal condition name has a representative (locally agreeing wherever needed), the canonical section order is precisely the two-step order modulo pointwise forced equality. At a natural first coordinate n, compare only row n; at the greatest first coordinate, compare all rows. The source permits preorders, hence the directed nonseparative Q is legitimate. These standard atomic forcing/name facts explain the mathematical interpretation of the actual internal canonical section construction; this package does not re-build the full forcing theorem or a global recursive translation for arbitrary forcing names. No dense-suborder invariance of CCC₃ is presumed: the package proves that a surjective compatibility-exact map preserves CCC₃ by pulling back the entire predense set, choosing a countable subfamily there, and taking its image. Thus it also applies to source name presentations with multiple representatives.

All the new set constructions and countability arguments are proved in arbitrary actual models of ZF, including internally finite fibers and actual countable predense subsets. No use of object-model AC is made. The ordinary countable-choice principle is encoded using actual ω-indexed set functions and their finite or infinite members, and proved equivalent to uniformization of a total internal relation on ω.

Files:
* `CCC3Base.lean`: actual preorder, compatibility, predensity and CCC₃ definitions; atomic P and directed Q; countable-cover choice extraction using least internal ordinal codes.
* `CCC3AtomicNames.lean`: actual finite-fiber section set, its preorder and maximum.
* `CCC3Necessity.lean`: predense family of singleton demands; every countable predense subfamily yields an internal choice function for an arbitrary countable relation.
* `CCC3Transfer.lean`: compatibility-exact surjection transfer; actual counterexample in any model with failure of relation uniformization.
* `CCC3SequenceChoice.lean`: equivalence to ordinary countable choice; `sequenceNecessity_derives_ZF : Derives ZF sequenceNecessitySentence`. The first-order sentence asserts exactly the actual section-coded two-step witness with both factors CCC₃ and the iteration not CCC₃ whenever countable choice fails.

Lean 4.36.0, pinned YesMetaZFC revision. Verification:
```sh
lake update
lake build
for f in CCC3Base CCC3AtomicNames CCC3Necessity CCC3Transfer CCC3SequenceChoice; do
  lake env lean --trust=0 -DwarningAsError=true "$f.lean"
done
```
