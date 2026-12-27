# Atomic and first-order forcing for the admitted symmetric name pool

## Atomic forcing

`KYAtomicForcing.lean` defines the equality and membership forcing relations by recursion on the lexicographic product of the well-founded immediate-subname relations from `KYForcingNames`. The two membership orientations allow either coordinate to decrease without reordering the pair. Atomic membership asks for a dense set of immediate witnesses. Atomic equality tests all active children on both sides. The file proves density closure, below-condition monotonicity, explicit equality decisions, the atomic truth equivalences, and the atomic symmetry lemma.

A nonempty upward-closed downward-directed filter is assumed to meet the syntax-defined witness and equality-decision sets below conditions of the filter when those sets are dense there. `Atomic.GenericOver.of_globalMeeting` derives this requirement from meeting globally dense sets in a ground collection, provided the globalizations of the designated obligations belong to that collection. The theorem does not assume genericity for all ambient dense sets.

## First-order set-theoretic language

`KYFirstOrderForcing.lean` uses equality, membership, conjunction, negation and existential quantification, a complete set of primitives for classical first-order set theory. Its forcing relation is recursive in the formula, with the no-extension clause for negation and the dense-witness clause for existence. Witnesses must be admitted names in `W`. Satisfaction quantifies exactly over `values W F`, the valuations of names in `W`.

* `FirstOrder.truth` proves both directions of the forcing truth equivalence for every formula, using child-closed atomic arena `A` containing `W`, admitted parameters, and only the specified local dense-set obligations.
* `FirstOrder.truth_childClosed` uses the same pool for quantifiers and atomic subnames when `W` is child-closed.
* `FirstOrder.truth_of_globalMeeting` supplies the globally-dense formulation with explicit ground eligibility of globalized obligations.
* `FirstOrder.symmetry` verifies all formulas under an action by order automorphisms preserving the admitted name pool.

The modules do not assert that a suitable generic filter exists in the ambient universe, that an abstract arena has the required ground-model closure, or that the interpreted membership structure satisfies ZF. They do not prove any instance of Karagila–Yuan Q4.1 or Q4.2 by themselves.

Verified using Lean 4.36.0 and Mathlib v4.36.0 with `--trust=0 -DwarningAsError=true`, in import order `KYForcingNames`, `KYAtomicForcing`, `KYFirstOrderForcing`. Axiom audits report only `propext`, `Classical.choice`, `Quot.sound` or a subset.
