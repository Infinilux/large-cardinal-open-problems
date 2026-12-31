# Generalized torsion in branch groups

Full Lean 4.36.0 / Std formalization of the new proof in
[BranchGroupsGeneralizedTorsion.md](../paper/BranchGroupsGeneralizedTorsion.md).
This answers the question about the branch examples in Theorem 4 of
[Fariña-Asategui–Merladet Urigüen–Ng](https://arxiv.org/abs/2612.40770)
and the branch-group part of the broader Question 7. It does not
assert the same for general weakly branch groups.

- `BranchPermutations.lean`: actual permutations (forward/inverse
  functions with verified inverse laws), subgroup, disjoint support
  commutation, equivariance and conjugation of subtree supports.
- `RigidIndex.lean`: actual rigid products, closure under products
  and inverses, grouping of rigid factors at a selected vertex,
  finite coset-cover pigeonhole yielding a strictly positive power
  in the rigid product, not a power premise.
- `GeneralBranchTorsion.lean`: moving vertex via level transitivity,
  construction of a nonidentity generalized torsion element and the
  actual telescoping product of conjugates. If all rigid factors
  happen to be trivial, the same finite-index argument yields an
  ordinary nonidentity torsion element. No weak-branch premise is
  needed.
- `BranchBiorder.lean`: strict total bi-invariant order on the
  subgroup, conjugate sign invariance and positive/negative product
  contradiction.
- `RootedBranch.lean`: concrete prefix-closed rooted trees, subtree
  region at any level from the finite ancestor prefix, actual
  induced level permutations and equivariance; normality of the
  rigid product; branch conditions on the faithful vertex
  permutations. Endpoints `RootedTree.every_branch_generalized_torsion`
  and `RootedTree.no_branch_biorder` use just the branch group
  definition (nontrivial level, tree automorphism action, level
  transitivity, finite index of the finite rigid product).

The full new source-obstruction argument is verified; the branch
examples' membership in the class is the source paper's Theorem 4,
not an additional theorem about specific GGS groups proved here.
No custom axioms, sorry, external mathematical bridge, or trusted
native computation. The faithful action model uses actual rooted
trees and finite coset representatives, not a postulated commutator
or generalized torsion witness.

## Strict verification
```sh
set -eu
export LEAN_PATH=.
for f in BranchPermutations RigidIndex GeneralBranchTorsion BranchBiorder RootedBranch; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh RootedBranch
```
