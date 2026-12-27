# Lean verification for the refined circulation bound

Run with Lean 4.36.0 (core Lean only):

```sh
lean --trust=0 -DwarningAsError=true CirculationBound.lean
```

- `of_cyclic_colors`: each closed, nonzero color-difference list satisfies the square of the sharpened integer circulation bound.
- `OrientationLaw.moment_from_ascent_counts`: literal ascent-count moments agree with signed-circulation moments for a reversal fiber. A transposition contributes one ascent in either ordering, and each long cycle has two possible directions.
- `OrientationLaw.variance_eq`: for a normalized finite rational law of reversal fibers, independently and uniformly orienting each long cycle gives four times excedance variance minus fixed-point variance equal to the expected sum of squared circulations.
- `OrientationLaw.chromatic_variance_bound`: the refined inequality for that law in color order. This endpoint proves the moment identity internally, rather than assuming it as in the earlier `consequence_of_covariance_identity` interface.
- `k4_strict_improvement`: exact verification for every ordering of the vertices of the uniform-permutation K₄ example. The variance is computed directly from all 24 permutations. The finite checks use kernel reduction.

The general results are stated on the finite cycle-fiber presentation of the law. The Lean code does not construct the equivalence between an arbitrary graph-supported permutation and the cycle decomposition that supplies its fiber, nor does it state the results over arbitrary real probability weights or formalize the chromatic minimum over all orders. In the paper's law, a reversal preserves graph support and cycle count and fixed-point count, hence preserves the weight of each orientation. The module prints its endpoint axiom dependencies.
