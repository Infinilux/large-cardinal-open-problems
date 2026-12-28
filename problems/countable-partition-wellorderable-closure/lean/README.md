# Venkataramani Question 10.2: well-orderable closure of the countable partition model

This package implements the existing paper proof [`PartitionModelWellOrderableClosure.md`](../paper/PartitionModelWellOrderableClosure.md), answering Brinda Venkataramani, *Choice principles in countable partition models*, [arXiv:2610.29752v1, Question 10.2](https://arxiv.org/html/2610.29752v1#S10), and the remaining case of Banerjee's Question 7.2. It proves well-orderable union closure for every ambient atom cardinal, including the source's κ ≥ ℵ_{ω₁} range. It does not claim the distinct threshold or dependent-choice questions in Question 10.3, or any transfer to atom-free ZF.

## Exact endpoint and scope

`Venkataramani.question10_2_ordinal` is the conclusion with **actual ordinal-indexed enumeration graphs**. The ambient set of atoms has type `α` with group `Equiv.Perm α`; `X` is any type of objects in an ambient set universe stable under that group action. `ActualPartition` is precisely a family of nonempty, pairwise disjoint blocks covering the atoms, expressed by unique membership; its number of blocks is at most the support bound θ. The equivalence between this actual partition and the convenient labelled presentation is proved in both directions, including the equality of their blockwise stabilizers. `FMOrdinalWO θ S` asserts an actual bijection `ν.ToType ≃ S` from a pure ordinal with a supported graph; permutations act on its object coordinate and fix the ordinal index. The corresponding formulation `FMWellOrderable θ S` uses actual set-coded well-order graphs, not a new hypothesis of pointwise support. Rigidity proves the equivalence between these formulations and a common support fixing each element.

The ambient proof applies to the paper's actual Fraenkel–Mostowski model: choose a rank-bounded set of objects containing the members of the family and all their translates. The recursive permutation action preserves rank, and the original paper's established Fact 2.1 provides standard hereditary-symmetry semantics of the permutation model. For hereditarily symmetric objects, a supported enumeration graph belongs to the model because its ordinal indices are pure and its objects are hereditary symmetric. `PartitionNormalFilter.lean` verifies the actual support filter closure, conjugation and atom stabilizers, as well as closure of symmetry under finite pairs and the support of the produced relation and its ordered-pair members. The package formalizes the full **new argument** with explicit support and ordinal-enumeration bridge; it does not reconstruct the entire background ZFA universe, reprove all axioms of ZFA in the class of hereditarily symmetric objects, or perform a symmetric-forcing construction in pure ZF. No new permutation-model assumption is needed for the union theorem; the theorem holds for every action of the actual full permutation group.

## Proof modules

1. `PartitionInvolutions`: full integer-orbit reflection; every permutation is a product of two involutions, including infinite cycles.
2. `PartitionBalanced`: explicit two-cycle representatives, fixed/moved cardinal calculations, conjugacy of balanced involutions.
3. `PartitionTwoBalanced`: actual two-way and three-way splitting of infinite cardinals; four conjugates of one balanced involution.
4. `PartitionFibers`: actual block stabilizers and simultaneous blockwise products; cardinal estimates including singular cardinals.
5. `PartitionRespecting`: an actual single balanced involution preserving all the finer labels in a large block.
6. `PartitionNormalGeneration`: one support refining only small original blocks into singletons, and a uniform four-conjugate bound over arbitrarily many large blocks.
7. `PartitionWellOrder`: actual supported well-order graphs, their rigidity, and the uniform union argument.
8. `PartitionSourceSemantics`: actual unlabelled partitions and their source blockwise stabilizers, equivalent to the labelled representation; `question10_2_actual_partitions`.
9. `PartitionOrdinalBridge`: actual pure-ordinal enumeration graph and equivalence with supported well-orders; `question10_2_ordinal`.
10. `PartitionNormalFilter`: standard normal support-filter and symmetric pair closure checks.

All ten modules were checked from an empty output directory with `lean --trust=0 -DwarningAsError=true` and the pinned Mathlib checkout. The final endpoint reports only `[propext, Classical.choice, Quot.sound]`. Run `lake build` under Lean 4.36.0. SHA256SUMS records the exact accepted source files.
