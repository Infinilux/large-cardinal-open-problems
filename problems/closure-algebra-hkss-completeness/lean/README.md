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

- `RoundTrip.lean`: executable formulae for natural comparison isomorphisms
  on both the Heyting-to-closure-to-Heyting and closure-to-Heyting-to-closure
  round trips; effective term map for the numerical envelope; decidable
  order computed from the meet operation.
- `Invariants.lean`: precise oracle-function and predicate interface,
  computable copies, exact quotients of d-computable copies modulo
  d-computable isomorphism; explicit encode/decode maps on these quotients
  and inverse identities. Proves equality of oracle presentation spectra
  and bijection of computation-dimension quotient types.
- `Named.lean`: the same quotient bijections for expansions by any finite
  tuple of named elements, with comparisons proved to preserve the names.
- `Spectra.lean`: copied unary relation is precisely the open-part image;
  actual relative preimage and image reductions, equivalence of intrinsic
  c.e. across all base-computable copies, and equality of relation degree
  spectra represented by all-oracle equivalence.
- `HKSS.lean`: packages all HKSS invariants, including exact structure
  degree spectra under the explicit Knight bridge, cardinal equality via
  actual bijections, all named dimensions, relation degree spectra and
  intrinsic c.e., and proves transfer from a matching original profile.

**Scope:** all the algebraic, effective presentation, isomorphism, and
invariant-transfer arguments of the candidate solution are represented
and proved. In the computability layer `OracleRules` is a precise
explicit hypothesis recording closure of an oracle's function and
predicate classes under composition, preimage/image, and the concrete
algorithms proved in the preceding modules (normalization, terminating
search, extension/restriction, rank and open-part decoding). The full
machine-level proof that actual oracle Turing computation satisfies
these rules is not internalized. `ExactSpectrumBridge` is the
explicit external Knight exact-spectrum theorem instance; nontriviality
of the closure copy is proved here. The source Bazhenov–Ng Heyting HKSS
theorem is likewise an external fact: the matching-profile theorems
transport its conclusions but do not reproduce its proof or formalize
all possible graph originals. Thus `hkss_invariant_transfer` is a
kernel-checked transfer relative to those standard external premises,
not an unconditional kernel-internal proof of all of computability
theory. No custom axioms.

## Reproduce

From this directory with Lean 4.36.0:
```sh
set -eu
export LEAN_PATH=.
for f in PrimeFilters Envelope Closure Isomorphism Coding Presentation Recovery Reindex Transfer RoundTrip Invariants Named Spectra HKSS; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh HKSS
```
The printed endpoint axiom sets contain only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`, or subsets).
