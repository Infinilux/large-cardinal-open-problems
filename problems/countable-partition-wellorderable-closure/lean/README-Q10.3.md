# Venkataramani Question 10.3, first independent question: sharp AC_WO threshold

This is the complete formalization of the existing paper proof [`PartitionModelChoiceThreshold.md`](../paper/PartitionModelChoiceThreshold.md), for Brinda Venkataramani, *Choice principles in countable partition models*, [arXiv:2610.29752v1, Question 10.3](https://arxiv.org/html/2610.29752v1#S10). The source asks (first independently stated question) whether for an infinite regular support bound θ<κ, the partition model satisfies AC_WO exactly when κ<ℵ_{θ⁺}. The proof verifies the result for every infinite θ<κ, without regularity; the separate second question about transfinite dependent choice is not asserted.

The final theorem is `Venkataramani.question10_3_first_actual`:

```lean
theorem question10_3_first_actual (θ : Cardinal.{u})
    (hθ : ℵ₀≤θ) (hα : θ<#α) :
    FMACWO α θ ↔ #α<ℵ_ (Order.succ θ).ord
```

Here `α` is the set of atoms, `#α` is κ, and `FMACWO` is the actual supported-choice formulation from `PartitionChoiceFMBridge.lean`: each family has a supported pure ordinal enumeration graph, each nonempty member consists of symmetric objects, and a choice must have a real function graph supported by the blockwise stabilizer of a partition of the source's actual nonempty disjoint blocks. A hereditary-symmetric family in the original permutation model supplies these hypotheses. The positive proof works for arbitrary actions on ambient object sets, a stronger statement than necessary; the negative proof gives the actual family of ambient-cardinality classes of subsets of the atoms, all of which are hereditary symmetric in the source model. The proof of `choice_graph_members` explicitly verifies support of the graph and of its constituent ordered pairs. As in the Q10.2 package, the classical background FM model construction and hereditary-symmetry semantics in source Fact 2.1 are used for this interpretation, not rederived as a new model of all ZFA axioms. No atom-free ZF transfer or forcing construction is asserted.

The main mathematical modules are:

- `PartitionCardinalSpectrum`: a single partition with ≤θ blocks can fix subsets of at most θ distinct cardinalities above θ. The proof codes a supremum by the first block size above it; no assumption of regularity is used.
- `PartitionPools`: list all allowable infinite block cardinalities below the threshold with ≤θ indices, and construct the exact cardinality of the uniform pool of singleton pieces and larger pieces in two private subpools.
- `PartitionTargets`: assign each actual target its required reserved pieces and distribute all leftovers only to admissible large targets; small targets receive exactly one singleton per original atom.
- `PartitionRegroup`: the union of pieces assigned to every target has exactly its cardinality. Cardinal arithmetic handles both possible cofinality cases, including no target of maximal size. A permutation is assembled from actual matched fibres.
- `PartitionUniformRefinement`: simultaneously combine the uniform partitions over the original support blocks, with ≤θ labels, establishing the uniform refinement/conjugation lemma.
- `PartitionChoice`, `PartitionChoicePositive`: choose the values in a single supported graph below the threshold, using ambient choice only after each individual member has a supported element with that one shared support.
- `PartitionChoiceNegative`: construct an actual pure-ordinal-indexed family of cardinality classes of subsets of atoms; using θ⁺ distinct cardinalities above θ (a subfamily of the source paper's class family) suffices for the spectrum contradiction. Each class is nonempty and invariant, the family is supported and well-orderable, and it has no supported choice graph.
- `PartitionChoiceThreshold`, `PartitionChoiceFMBridge`: exact positive/negative equivalence and literal unlabelled partition/ordinal/function-graph support semantics.

All ten new modules and the ten reused Q10.2 modules were independently rebuilt from an empty output directory with Lean 4.36.0, pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `--trust=0 -DwarningAsError=true`. The final theorem has only the kernel standard dependencies `[propext, Classical.choice, Quot.sound]`. No admissions or new mathematical axioms. The separate Q10.2 proof remains unchanged.
