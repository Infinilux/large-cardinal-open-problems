# Lean verification for the refined circulation bound

Run with Lean 4.36.0 (core Lean only):

```sh
lean -DwarningAsError=true CirculationBound.lean
```

- `of_cyclic_colors`: each closed nonzero color-difference list satisfies the square of the sharpened integer circulation bound.
- `consequence_of_covariance_identity`: the bound passes to a finite nonnegative rational weighted sum, conditional on the covariance identity and minimum property used in the paper.
- `k4_strict_improvement`: exact verification for every ordering of the vertices of the uniform-permutation K₄ example. The variance is computed directly from all 24 permutations. The finite checks use kernel reduction.

The source's graph-supported covariance identity itself is not formalized; the Lean file explicitly takes that identity as an input. This is not an unconditional formalization of the original graph/probability theorem. The file prints the axioms for the three endpoints.
