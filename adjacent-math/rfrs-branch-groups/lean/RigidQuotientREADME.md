# Fariña-Asategui–Merladet Urigüen–Ng Question 23

This Lean 4.36.0 / Std development formalizes the exact first-level
rigid-stabilizer quotient calculation in
[FirstLevelRigidQuotient.md](../paper/FirstLevelRigidQuotient.md), using
the actual ternary rooted-tree action of the three recursive
automorphisms in [the source paper, §4](https://arxiv.org/html/2612.40770v1).

- `RigidLattice.lean`: seven integer coordinates, nine section
  exponents, injectivity, the three exact axis intersections,
  integer relation lattice, explicit Smith normal form and quotient
  isomorphism (four free integers and two residues modulo 2).
- `Schreier.lean`: actual six-letter word sections under the stated
  wreath recursion, including inverses; computes the finite Schreier
  correction table and telescoping identity. The full image of
  first-level stabilizer words is exactly the seven-vector lattice.
  Both inclusions are proved, including explicit words for arbitrary
  signed integer combinations.
- `TreeAction.lean`: actual action at arbitrary finite vertex depth,
  concatenation, inverse, equivalence by actions on all vertices,
  sections, and first-level stabilizer group operations/laws.
  Rigid stabilizers use triviality on the other entire subtrees.
- `ExactRigidQuotient.lean`: genuine rigid lifts and cancellation of
  unwanted sections, preimage of the axis-sum lattice, equality of
  actual cosets iff the normal forms agree, quotient of the actual
  tree-action stabilizer, explicit mutually inverse maps preserving
  multiplication to the literal product type
  `Int × Int × Int × Int × Fin 2 × Fin 2`, and infinite index.
  The main endpoint is `exact_quotient`; the separate
  `nonbranch_from_abelianization` proves infinitely many distinct
  rigid cosets using only the source abelianization, not Lemma 22.

- `RigidLift.lean`: source Lemma 21/22 lift construction internalized.
  The three generator commutators have explicit rigid witnesses;
  normality under conjugation follows from actual first-coordinate
  fractality. Arbitrary zero-exponent words are reduced by permutation
  and inverse-pair cancellation, using the actual commutator lifts.
  Transport to all three coordinates proves `rigid_lift_proved`.
- `Abelianization.lean`: source Lemma 18(iii)/Corollary 20 internalized.
  Nonempty positive/negative relators are excluded by strictly shorter
  nonempty sections (including pure generator powers). A mixed relator
  cyclically rotates to a negative–positive pair, whose three sections
  can be shortened by actual cancellation. The exponent-sum transform
  is injective, proving `abelianization_proved`.
- `CompleteQ23.lean`: truly unconditional `q23_exact`,
  `q23_kernel`, and `q23_not_branch`, with actual group quotient
  projection and no finite first-level coset cover of the entire G3.
  Also proves depth/prefix preservation of the recursive action.

**Scope:** **full original Q23 negative answer and strengthened exact
quotient**, now in the explicit recursive ternary rooted-tree group,
with both previously imported source inputs independently proved.
No external mathematical hypotheses, custom axioms, sorry, or trusted
native computation in the unconditional endpoints. Printed axiom sets
contain only standard Lean axioms. The concrete development does not
depend on a Mathlib group API; words are quotiented by their actual
actions on all finite vertices, not by an assumed presentation.

## Verify
From this directory:
```sh
set -eu
export LEAN_PATH=.
for f in RigidLattice Schreier TreeAction ExactRigidQuotient RigidLift Abelianization CompleteQ23; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh CompleteQ23
```
