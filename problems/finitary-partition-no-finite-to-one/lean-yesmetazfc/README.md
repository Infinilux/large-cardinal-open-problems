# Shen / Hu–Shen: no finite-to-one map from finitary partitions

[Shen, Question 5.1(1)](https://arxiv.org/pdf/2309.00235#page=18), repeated as
[Hu–Shen, Question 5.1](https://arxiv.org/pdf/2407.10183v4#page=8), asks whether
an infinite set can receive a finite-to-one map from the set of all its
finitary partitions. This is a single mathematical question.

[FinitePartition.lean](FinitePartition.lean) proves the negative answer in
an **arbitrary model of ZF**. Its final theorems are
`Shen.Shen_Q5_1` and `Shen.Shen_Q5_1_actual`. The definitions model the
internal natural numbers, finite sets, partition blocks, and graph of the
function as actual sets. A finite fibre is witnessed by an internal
injection into some internal finite ordinal. There is no uniform
finite-fibre-size bound, no internal axiom of choice, no external
well-foundedness, no transitivity and no standardness hypothesis.

The [paper proof](../PaperProof.md) uses earlier results of Shen. This
formalization supplies all the necessary special cases directly; those
earlier results are not assumed as unformalized hypotheses.

## Proof structure

* `complete_exists` builds an actual finitary partition from disjoint
  nontrivial finite blocks by adding singletons.
* `greedy_row_exists_unique` constructs a canonical injection of the
  model's omega into the range of a finite-to-one omega map. The map
  always chooses the least index whose value has not appeared earlier.
* `not_DI_of_partition_ff` shows that a hypothetical finite-to-one map
  forces its target to be Dedekind finite. Otherwise, disjoint omega rows
  can be extended canonically. Each old element has its own private
  infinite collection of disjoint pair blocks; its finite fibre realizes
  only finitely many singleton patterns on these blocks. Choose the least
  missing pattern, and vary an additional free pair to produce infinitely
  many distinct finitary partitions avoiding all old outputs. Iterating
  this construction by internal transfinite recursion contradicts
  Hartogs' theorem for the target.
* `closure_exists` establishes the least finite forward/backward closure
  under the finite-to-one map on nontrivial finite subsets induced by the
  given map. Each step is internally finite, and a nonstabilizing
  internal omega run yields the forbidden injection into the target.
* `size_unbounded` proves that the sizes of singleton closures are
  unbounded in omega. The argument uses the map on **all** nontrivial
  finite subsets, so an arbitrarily large finite subset is contained in
  its output's singleton closure.
* `nonsingletons_bounded` gives the required partition lemma: for any
  internal function p into omega, any internal finitary partition's
  nonsingleton blocks have bounded p-values. Otherwise, keeping all blocks
  meeting each p-tail produces a finite-to-one omega map into the
  partition space, contradicting the target's Dedekind finiteness.
* `eventually_in_point_closure` uses equality of pair closures to
  partition the target; outside a bounded set of size labels the
  corresponding class is a singleton. Finally `final_contradiction`
  constructs an increasing countable family of finite sets covering the
  infinite target. After adjoining one fixed pair, each repeated value
  has only finitely many indices, forcing a forbidden injection.

All recursions, graph constructions and least choices are internal to
ZF. The Lean metatheory uses the standard classical foundations; this
does not impose the axiom of choice on the modeled universe.

## Reproduction

Lean 4.36.0 with the pinned YesMetaZFC dependency:

```sh
lake update
lake --no-cache build
lake env lean --trust=0 -DwarningAsError=true FinitePartition.lean
```

The main file prints the axioms of eight principal theorems. Each
depends only on Lean's standard logical foundations (`propext`,
`Classical.choice`, `Quot.sound`); no custom axiom or admitted proof is used.

Dependency: [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC), commit
`fdf328e5e071457225cbe981b98f7091b7e341b5` (Apache-2.0).
