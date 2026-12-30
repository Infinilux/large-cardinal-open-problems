# Kim Question 8.12: stability is contained in every proposed dividing line

Source: Joonhee Kim, [arXiv:2609.36394v4](https://arxiv.org/html/2609.36394v4#S8), Question 8.12, Definitions 3.1(iv), 3.3, 3.4. The higher-arity analogue uses Definitions 10.1(iv), 10.2 and 10.4.

The final theorem is `KimStableLeastElement.question812`, in `KimQ812.lean`.
It uses real Mathlib first-order formulas, models and complete types (the
native `Theory.CompleteType` in the language with named parameters).
The conclusion says that a theory stable in the standard cardinal sense
cannot be excluded by any configuration in the source class. Indeed the
same proof handles the analogous finite higher-arity configurations.

* `SourceCofinal` gives the source's cofinality and full finite-similarity clause. The `k=1` case represents each original index by its unique singleton tuple, so it is the original cofinality in Definition 3.1(iv).
* `SourceVII` is the source's finite-similarity condition (vii), and implies that the nonempty negative family contains a set whose tuple types are covered by the positive set. The stronger remaining source conditions are not needed.
* `Excludes` uses actual generalized indiscernibles and finite consistency for the positive and negative formula families. Finite consistency in a model is equivalent to consistency of the formula instances over that model, by compactness; the code also constructs the required positive realization by an ultrapower.
* `StableAt` states the conventional cardinal complete-type bound over parameter sets of size at most the specified infinite cardinal in models of T, for all finite variable tuples. This is a standard cardinal formulation of stability; no hypothesis about finite splitting rank or definability of types is used in its place.

## Proof architecture

1. `KimTreeRank.lean`: finite binary splitting rank.
2. `KimRankFormula.lean`: every finite rank threshold of a definable set is itself an actual first-order formula in its parameters.
3. `KimRank.lean`: Suppose the positive/negative configuration is realized. Restrict the realizing local type to a finite sample minimizing finite splitting rank. Cofinality moves a finite inconsistent negative family beyond that sample; one of its tuples is negative at the realizing row, yet has exactly the same type over the sample as a positive tuple. Each side of the resulting split retains the minimal rank, contradicting its definition. Thus the witnessing formula has arbitrarily deep finite splitting trees.
4. `KimRealization.lean`: realizes a merely finitely consistent positive family in an actual model of T by an ultrapower; a finitely inconsistent negative formula family remains inconsistent by Łoś's theorem.
5. `KimTreeInstability.lean`: compactness turns arbitrary finite splitting rank into binary branching along a well-order of suitable size for any infinite cardinal κ. A least cardinal θ with 2^θ>κ yields at most κ many node-parameters and more than κ distinct branches. Different branches are separated by an actual formula instance over those parameters. This gives more than κ distinct genuine complete types and disproves the κ-stability bound.
6. `KimQ812.lean`: applies the instability theorem to each source-style configuration, proving Question 8.12 (as well as the higher-arity stability inclusion).

The type-count argument gives a direct route that does not import the stable-type-definability theorem used in the paper proof. Neither the absence of the order property nor its equivalence with finite binary splitting rank is an unverified additional axiom.

## Reproduction

Lean 4.36.0 and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake update
lake exe cache get
lake build
lake env lean --trust=0 -DwarningAsError=true KimQ812.lean
```

All listed endpoint axioms are only propext, Classical.choice and Quot.sound.
