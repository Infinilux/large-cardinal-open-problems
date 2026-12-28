# Banerjee Question 6.2: choice for pairs implies Q3 in ZF

In A. Banerjee, *Maximal independent sets, variants of chain/antichain
principle and cofinal subsets without AC*, Comment. Math. Univ. Carolin.
64 (2023),
[published paper, Question 6.2, p. 156](https://dml.cz/bitstream/handle/10338.dmlcz/151857/CommentatMathUnivCarolRetro_64-2023-2_1.pdf#page=21),
the second explicit question asks if there is a model of ZF or ZFA
where AC2 holds but Q3 fails. This package establishes **AC2 implies Q3
in ZF**, ruling out a model of ZF of that kind. It does not formalize
the separate permutation-model arguments (with atoms), the converse,
or all of Questions 6.1–6.2.

* `PairChoiceBipartite.lean`: Defines the even-step equivalence as the
  intersection of actual set-coded equivalence relations containing
  pairs of vertices with a common neighbor. If no edge has equivalent
  endpoints, each edge determines an unordered pair of distinct
  equivalence classes. This actual family has an internal choice
  function by AC2, and the selected vertices form a bipartition.
* `PairChoiceProduct.lean`: Constructs the direct (categorical)
  product of actual graph relations. An actual product bipartition's
  column is constant on the even-step equivalence whenever the other
  vertex has a neighbor. Hence under AC2 a bipartite direct product
  has a bipartite factor.
* `HajnalThree.lean`: Equates bipartitions with actual color maps to
  the model's ordinal two. If G has chromatic number three and H
  has no finite coloring, neither is bipartite. Their direct product
  is therefore not two-colorable; projecting the three-coloring of G
  supplies a three-coloring. The definition of ordinal three is
  inhabited in each actual model with an internal omega.

This is an equivalent choice-free route to the existing paper proof's
AC2 implication, avoiding explicit parity arithmetic on closed walks.
It uses no internal choice other than the hypothesis AC2, and uses no
internal compactness principle.

The exact formal endpoints are
`BanerjeeQ62.question6_2_direction`,
`BanerjeeQ62.no_AC2_countermodel_Q3`,
and
`BanerjeeQ62.q62direction_derives_ZF : Derives ZF q62DirectionSentence`.
All graphs, functions, equivalence relations, sets of unordered pairs,
colors, and products are model-owned. Lean's host classical axioms
do not construct internal choices.

## Reproduction

With the pinned YesMetaZFC dependency and Lean 4.36.0:

```sh
lake update
lake --no-cache build
lake env lean --trust=0 -DwarningAsError=true PairChoiceBipartite.lean
lake env lean --trust=0 -DwarningAsError=true PairChoiceProduct.lean
lake env lean --trust=0 -DwarningAsError=true HajnalThree.lean
```

The final endpoints print only the three standard Lean axioms,
`propext`, `Classical.choice`, `Quot.sound`; no admitted proof or
custom axiom is present.
