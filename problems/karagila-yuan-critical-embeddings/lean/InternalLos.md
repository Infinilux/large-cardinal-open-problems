# Internal Łoś for the uniform-support construction

Source: [UniformSupportConstruction.md](../../problems/karagila-yuan-critical-embeddings/paper/UniformSupportConstruction.md), Section 3.

This is the logical ultrapower step, separately from constructing the symmetric extension and proving its U-choice. Admissible subsets and graphs are represented by explicit predicates. U's axioms apply only to admissible subsets. The quotient is formed from the subtype of functions with W-internal graphs, never from all ambient functions.

- `totalize` extends the internal U-choice graph by a constant graph on the internal complement. Its graph is identified explicitly with the union of two admitted graphs; the ambient choice of unique values is not an internal choice principle.
- `exists_internal_witness` uses ordinary base-model Separation and bounded Collection to obtain an internal set-coded family rather than applying U-choice to a proper witness class. Intersecting the U-large choice domain with the existential truth set produces an admissible witness.
- `los` proves both directions by first-order formula induction, and `diagonal_elementary` proves elementarity of the constant-function map in the membership language (negation, conjunction and existential quantification generate the remaining connectives).

Inputs still to instantiate in the symmetric model are the internal graph/set closure, ordinary base-model Separation and Collection, and U-choice. This file does not assert well-foundedness, set-likeness, or the rest of the symmetric extension construction.

Check with Lean 4.36.0: `lean -j1 --trust=0 -DwarningAsError=true problems/karagila-yuan-critical-embeddings/lean/InternalLos.lean`. Only Std is needed.
