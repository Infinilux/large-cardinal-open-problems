# Audit of the coded-ground inputs to the actual-W ZF theorem

The input here is a fixed transitive coded ground with an actual model of the pure ZF presentation on its membership subtype. This is not inferred from consistency or a large-cardinal hypothesis. It is not an input asserting that the evaluated symmetric W satisfies ZF.

## Discharged from ordinary ground axioms

* Ground Empty Set, Pairing, Union, and the **ground** power set follow from the corresponding internal axioms and transitivity. The ground power set is exactly the ground subsets of a ground set, not its ambient power set.
* Cartesian product is also verified: it lies inside the ground power set of the ground power set of the union of its factors, and a pure membership formula selects exactly the Kuratowski pairs.
* Any one predicate represented on a ground bound by an internal first-order formula with ground parameters has its exact filtered set in the ground. The proved `sep_ground_of_definable` does not close the ground under arbitrary ambient predicates.
* Given syntax-only `RootCoding` (ground condition-code set, injective condition encoding and exact decoder completeness for pairs with already-decodable children), the empty check name and the top-labelled Pairing name are admitted by explicit ground code operations.
* Given internal definability of the bounded HS candidate predicate, `powerOps_of_groundZF` constructs the prior `GroundPowerOps` package; Pairing, Union, Product and relative Power Set need not be separate assumptions in that package.
* Given exact internal definability of the forcing-cut predicate on one ground bound, `groundSeparation_of_coded_cut` constructs the cut as a subset of that bound, decodes it, proves its entries are exactly those of `separationName`, and obtains the prior `GroundSeparation` field. The bound is the product of the ground condition-code set and the double union of the original name code. Neither genericity nor truth in W is used for that ground admission.

## Inputs that are not furnished by transitivity and ordinary closure alone

| Contract field or bridge | What is still needed for the concrete Karagila–Yuan ground |
| --- | --- |
| `decreasing`, `normal`, `orderAction`, `topFixed` | Properties of the actual block-support chain and the automorphism action on the ordered condition set. Ground ZF does not certify an arbitrary externally specified action. |
| `groundAction` | A coded ground action and a proof that recursive translation of an admitted name is admitted. If an acting map is specified only externally, transitivity does not place it or its image in the ground. |
| `topActive` | A nonempty generic filter containing the weakest condition, when the latter is a greatest element. This is not a ground-model theorem about an arbitrary external filter. |
| `emptyAdmitted`, `omegaAdmitted` | Empty is discharged under `RootCoding`. For omega one also needs the actual ground check-name recursion and its compatibility with decoding. Having ground omega is not the same as admitting all ambient check names, and check omega as one ground object does not itself require external sequence closure. |
| `basicCodes` | Top-labelled Pairing is discharged at the exact name-admission level. Union still requires the actual refined root-code construction: the ground-coded order tests common refinements of two root conditions, and one filters a ground bound of the condition/grandchild pairs. The contracts still ask for its decoder correctness. |
| `powerCodes` | Exact decoder syntax/no junk, a ground condition-code set and encoding, plus definability of `CodedCandidate` (including hereditary symmetry/support and root-boundedness) in the specific ground. The verified constructor discharges the ordinary set operations, not the candidate definability. |
| `separation` | `ForcingCutDefinable`: agreement of the ambient recursive forcing predicate with an internal ground formula, on the displayed condition/child-code bound and with ground parameters. A forcing truth lemma for an external valuation does not automatically establish this ground definability. |
| `generic` | The actual filter and ground eligibility of the atomic/formula dense obligations, or of their globalizations. Genericity over ground sets is not genericity against all ambient dense sets. |
| `collect` | Ground-parameter definability of the same-condition witness relation and of admissible HS names. Ground Collection/Replacement can then collect witnesses over the ground code bound; the subgroup orbit and condition/output root image must also be constructed as ground codes with checked decoding. A small ambient choice of witnesses, already verified separately, does not give ground admission. |

Finite tuples of already ground codes can be built internally. Closure under externally selected countable sequences of names or conditions, used by other extraction/gluing or tail-closure arguments, is a separate condition; transitivity and internal Replacement do not imply it. If the support sequence and forcing data are definable in the actual ground then their internal use is different from importing an arbitrary external sequence.

The verified source uses Lean 4.36.0, pinned Mathlib v4.36.0, `--trust=0 -DwarningAsError=true`. All audits report only the standard Lean axioms. This is an interface reduction and does not establish the concrete ground, a consistency implication, Q4.1 or Q4.2.
