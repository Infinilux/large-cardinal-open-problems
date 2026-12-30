# Parse-tree-size DSL synthesis (Krogmeier–Madhusudan, OOPSLA 2025, §6)

Formalization of the candidate solution in [the paper proof](../paper/ParseTreeSizeUndecidability.md).
Lean 4.36.0, Std only. No `sorry`, custom axioms, or unproved arithmetic-gadget premises.

- `ParseTreeSize.lean`: actual ranked ground trees, grammar-production derivations
  (including every mixed choice of the auxiliary P production), terminal and expansion
  counts with weights α>0, β≥0; exact unique-recognized low/high parses and their costs.
  The shared start nonterminal admits all the tagged productions. The learning
  condition is expressed on parses consistent with training/testing, with ties allowed.
  The selected expression has a unique admitted parse, by `exact_test`.
  `synthesis_iff_arithmetic` proves the complete reduction from arbitrary finite
  positive-integer addition, multiplication, equality and constant circuits.
- `Automata.lean`: complete deterministic bottom-up finite-state algebras with
  exhaustive finite state lists. Actual automata for the tests, training, and
  two-variable meta-grammar. `equality_nonregular` rules out every such recognizer,
  even one required only to be correct on the valid independently varying grammar
  encodings. The grammar code stores the varying production right-hand sides;
  fixed start/Z rules are implicit. This proves the nonregularity branch of the
  original open question (deterministic automata; standard determinization identifies
  these with regular tree languages).
- `FiniteGrammar.lean`: actual finite enumeration of all parses, an executable
  fixed-candidate solver with `solvedBool_iff`, finite-state recognition of the full
  independent-length meta-grammar, `fixed_examples` guaranteeing that the example
  shapes/recognizers do not depend on the unknown lengths, and
  `regular_meta_reduction` proving the exact positive-circuit reduction with
  the regular meta-grammar and executable learning tests. The grammar serialization
  records length lists, with the circuit, reference names, and fixed productions
  reconstructed from the input system. Unused auxiliary lengths do not affect the
  candidate language.

**Scope:** nonregularity and the positive arithmetic circuit → DSL reduction are
proved. The source's remaining undecidability argument uses the external
Davis–Putnam–Robinson–Matiyasevich theorem and the polynomial-to-positive-circuit
normalization; these are not yet internalized in Lean. No claim that a Lean
`Decidable` instance by itself is an effective algorithm. Fixed universal
Diophantine predicate, machine-level undecidability and r.e.-completeness likewise
remain outside this batch.

## Verification

From this directory with Lean 4.36.0:
```sh
set -eu
export LEAN_PATH=.
for f in ParseTreeSize Automata FiniteGrammar; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh FiniteGrammar
```
The endpoint `#print axioms` reports only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`, or subsets).
