# Escardó Q6.18 and Remark 6.5: constructive comparison implies LPO

**Source.** Martín Hötzel Escardó, *Compact totally separated types*,
[arXiv:2609.10447v4](https://arxiv.org/pdf/2609.10447v4), 12 November 2026:
[Question 6.18, p. 61](https://arxiv.org/pdf/2609.10447v4#page=61) and
[Remark 6.5, p. 55](https://arxiv.org/pdf/2609.10447v4#page=55).
The comparison is the initial-segment simulation order of §5.1, p.42.
The Brouwer constructors and their four interpretations are those of
Definitions 6.1 and 6.6: standard supremum, standard countable sum,
compact extended supremum, and compact extended sum. The superscript
compact sum is not the separate fifth, subscript-1 interpretation.

## Principal endpoints

The following **constructive** Lean theorems answer both comparisons in Q6.18
and the independent Remark 6.5 affirmatively:

* `BrouwerComparison.question6_18_sup`: all standard-to-compact supremum
  simulations imply LPO.
* `BrouwerComparison.question6_18_sum`: all standard-to-compact sum
  simulations imply LPO.
* `BrouwerComparison.question6_18`: both implications, separately.
* `BrouwerComparison.remark6_5`: discreteness of the underlying type of every
  standard interpretation implies LPO.

The first formulation of each theorem uses Lean propositions for the
existence of simulations or decidable equality. Crucially, there are also
**untruncated, witness-producing** counterparts:

* `BrouwerComparison.question6_18_sup_witness`
* `BrouwerComparison.question6_18_sum_witness`
* `BrouwerComparison.remark6_5_witness`

These are actual dependent functions. The comparison hypotheses provide a
simulation with the Type-valued initial-segment lifting operation of the
source's §5.1, not a mere proof of existence. The conclusions have type
`WitnessLPO`: for each binary sequence, a point of the disjoint sum of
a witnessed true bit and a proof that all bits are false. Flipping all bits
gives the equivalent convention about zeros versus all ones. The
finitely many bits examined and `Nat.find` for the decidable binary predicate
give actual natural-number witnesses in the applicable cases.

No `Classical.choice`, excluded-middle axiom, LPO axiom, custom axiom, or
`sorry` is used. The only reported dependencies for all seven endpoints
(three separate logical implications, the combined Q6.18, and the three
witness functions) are `propext` and `Quot.sound`. This is a direct
formalization in Lean's proof-irrelevant type theory, with real quotient
types implementing supremum. It is not a claim to have compiled the
author's complete univalent Agda library.

## Actual constructions

1. `ConstructiveOrdinal.lean`: extensional well-founded transitive
   proposition-valued orders, initial-segment simulations, their
   injectivity and pointwise uniqueness. Their supremum carrier is the
   quotient of the disjoint sum of all points by well-founded,
   back-and-forth equality of predecessor ranks. The ordinal comparison,
   well-foundedness, extensionality, canonical simulations and joint
   surjectivity are proved constructively.
2. `ConaturalOrdinals.lean`: decreasing binary conaturals, finite
   witnesses, the finite-conatural predecessor rule, and actual extended
   fibers (dependent products over the singleton-or-empty witness
   type, with strict comparison requiring a finite witness).
3. `BrouwerInterpretations.lean`: real lexicographic ordinal sums,
   constructive extensionality with trichotomous indices or inhabited
   fibers, original Brouwer inductive type and all four recursive
   interpretations. It also gives the explicit finite-ordinal maps.
4. `StandardOmega.lean`: the standard supremum of the finite nonempty
   numerals is omega, with concrete rank maps; the compact counterpart
   consists of extended finite summands. Any simulation between their
   successors sends the top to the top, because infinitely increasing
   ranks cannot occur below a finite summand point. Predecessor-existence
   at a specified partial point decides conatural finiteness.
5. `SumComparison.lean`: the source's two marker points in the constructed
   standard sum; the compact outer first block is actually the conatural
   ordinal, via initial simulation and surjectivity onto that block.
   The finite index of the marker, or uniqueness of simulations in the
   complementary case, forces the required decision.
6. `StandardDiscreteness.lean`: actual 0/1 supremum and two successor
   points in a further standard interpretation. Their equality is
   equivalent to finite conatural membership; discrete equality decides it.
7. `ComputationalWitnesses.lean`: the untruncated source signature and
   witness-level versions. In particular, a quotient recursor gives the
   natural coordinate of the standard omega interpretation, so the
   first comparison uses the supplied simulation lift, without needing
   to choose a witness from a mere existential.
8. `SupremumUniversal.lean`: the actual quotient has the full
   least-upper-bound property for initial-segment simulations, with the
   uniquely determined mediating simulation. This separately verifies
   that the interpreted supremum is the source's ordinal operation.

## Reproduction

Lean 4.36.0, Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
In a matching Mathlib environment compile the eight modules listed above
in the indicated order, using a fresh output directory first on LEAN_PATH:
`lean --trust=0 -DwarningAsError=true -R "$SRC" -o "$OUT/$MODULE.olean" "$SRC/$MODULE.lean"`.
The axiom printouts in the last files are intentionally included.
For an independent kernel verification, export `question6_18`,
`remark6_5`, all three witness functions and `sup_le` together and allow
only `propext` and `Quot.sound` in Nanoda (in particular not
`Classical.choice`).

This counts Q6.18 once and Remark 6.5 once; the two computational witness
versions and the ordinal constructions are not additional open problems.
