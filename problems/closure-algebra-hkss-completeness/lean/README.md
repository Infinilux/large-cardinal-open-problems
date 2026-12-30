# Boolean-envelope transfer for the closure-algebra HKSS question

Bazhenov 2021 §4; see [candidate paper proof](../paper/ComputableBooleanEnvelope.md).
Lean 4.36.0, Std only. The implementation uses an explicit interface for
Heyting algebras and actual generated Boolean truth sets, not an abstract
assumption that the desired transfer exists.

## Formalized

- `PrimeFilters.lean`: actual countable prime-filter separation by a
  descending greedy chain, with no prime extension premise.
- `Envelope.lean`: Boolean terms, effective CNF normalization, exact
  clause and equality criteria with an executable order-relative
  equality test, the actual Boolean truth-set envelope, greatest
  Heyting element below a term, and representation independence.
- `Closure.lean`: Boolean operations, embedded lattice, actual
  interior/closure operations and their laws, characterization of opens,
  and recovery of Heyting implication.
- `Isomorphism.lean`: extension via inverse images of prime filters,
  closure-preserving isomorphisms, restriction to open elements, and both
  round trips.
- `Coding.lean`, `Presentation.lean`: injective natural term coding with
  bounded executable decoding; least canonical term code using only
  lattice order; actual code operations, decidable open predicate,
  computable inclusion and open decoder, and executable term maps.
- `Recovery.lean`: in arbitrary Nat-domain closure copies, actual
  decidable open domains with inherited Heyting operations and recovered
  implication, abstract isomorphism to H, generation by opens, and an
  executable bounded-stage search for a term representing any element,
  proved to terminate.
- `Reindex.lean`: rank and bounded nth-element search on infinite
  decidable subsets of Nat, proved terminating; both Nat-domain
  presentation constructions (logical total maps with verified executable
  stage implementations).
- `Transfer.lean`: actual restriction/extension of isomorphisms between
  arbitrary Nat-domain copies, inverse round trips, extension computed by
  finite term search/evaluation from the input diagrams and input
  isomorphism, exact unary relation transport with nonopens excluded,
  and the finite-stabilizer nontriviality condition.

Key endpoints: `prime_separation`, `equalBool_iff`,
`interior_greatest`, `closure_join`, `implication_recovered`,
`normalize_iff`, `recoveryIso`, `decodeStage_total`,
`extension_algorithm`, `restrict_extend`, `extend_restrict`,
`relation_roundtrip`, `relation_transport`, `nontrivial`.
The concrete algorithms take the input diagrams/operations as parameters.
No `sorry` or custom axioms.

**Scope:** the algebraic construction, executable presentation algorithms,
relative isomorphism transport and pointwise relation transport are proved.
The full formal theory of oracle Turing degrees, d-computable isomorphism
classes/cardinal dimensions, and intrinsic c.e. relation spectra is not
yet internalized. In particular the source's Heyting HKSS theorem
(Bazhenov–Ng Thm. 1.6) and Knight's exact-spectrum theorem are external results;
this batch does not claim a kernel-internal unconditional HKSS-completeness
theorem. The next step is a precise formal transport of all HKSS invariants.

## Reproduce

From this directory with Lean 4.36.0:
```sh
set -eu
export LEAN_PATH=.
for f in PrimeFilters Envelope Closure Isomorphism Coding Presentation Recovery Reindex Transfer; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh Transfer
```
The printed endpoint axiom sets contain only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`, or subsets).
