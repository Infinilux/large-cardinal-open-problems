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

- `Polynomial.lean`: shift nonnegative variables and express natural
  polynomial expressions as differences of positive expressions; compile
  positive expressions into finite addition/multiplication/constant circuits
  using indexed shared subterms, with both directions of correctness. The
  endpoint `polynomial_synthesis_iff` is the full polynomial solvability
  reduction, and `positive_circuit_fixed` preserves a chosen input value.
- `Computability.lean`: explicit executable finite-register-machine
  syntax, bounded execution, code injection and exhaustive program
  enumeration; `selfAcceptStage` is a bounded stage predicate for diagonal
  self-acceptance, and `selfAccept_undecidable` proves no total decision
  machine exists by complementing a putative decider on its own code.
- `FixedInput.lean`: exact regular meta-language with one prescribed input
  comb length; all learning examples/circuit stay fixed as the parameter
  varies. `fixed_polynomial_synthesis`, `diophantine_fixed_family`,
  `fixedSynthesis_stage_iff` provide the parameterized reduction and
  executable bounded-stage enumeration of solutions.
  `fixed_DSL_effective_boundary` derives the undecidable enumerable fixed
  family in the explicit machine model from `DPRM_SelfAcceptance`.

**Scope:** nonregularity, arithmetic/polynomial reduction, fixed-input
regular meta-language, exact finite candidate solver, executable stage
enumeration, and the diagonal undecidability theorem are proved. The only
external substantive mathematical theorem in the machine-level fixed
family undecidability endpoint is the indicated instance of the classical
Davis–Putnam–Robinson–Matiyasevich theorem (DPRM), represented as an explicit
propositional hypothesis, not an axiom or a claim of DSL undecidability.
The stage predicate is an executable bounded computation; the full theorem
that such computations are Diophantine and machine compilation of the
general finite tree automaton instance are not internalized. General
many-one r.e.-hardness follows using DPRM via the proved
`diophantine_fixed_family`; the external theorem remains unformalized.

## Verification

From this directory with Lean 4.36.0:
```sh
set -eu
export LEAN_PATH=.
for f in ParseTreeSize Automata FiniteGrammar Polynomial Computability FixedInput; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh FixedInput
```
The endpoint `#print axioms` reports only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`, or subsets).
