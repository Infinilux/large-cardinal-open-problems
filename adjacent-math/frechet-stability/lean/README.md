# Intermediate exponent Fréchet stability (Almira Remark 5.2)

Formalizes substantial constructive parts of the candidate paper
[proof](../paper/IntermediateExponentDecompositionAndMixedBounds.md).
Lean 4.36.0, Std only, over Archimedean ordered fields where order/limits
are needed, and additive groups for the pure and mixed differences.
No `sorry` or custom axioms.

- `Discrete.lean`: actual discrete pure difference operator; bounded
  polynomial sequence with zero m-th difference is constant (from
  Archimedeanness), finite-sum linearity.
- `Difference.lean`: actual additive-group translations, mixed
  differences, permutation and append laws, pure difference on arithmetic
  sequences, finite-difference commutation in two variables, and exact
  diagonal cancellation of a bounded family of quotient polynomials.
- `Limits.lean`: epsilon/N sequential convergence over an ordered field,
  sum/subtraction, continuity, uniqueness and passage of two-sided bounds
  to limits, finite-sample pure-difference convergence, and open convex
  interval support.
- `Cosets.lean`: positive approximating sequences from dense fibres,
  actual density of fibres of a surjective additive quotient killing the
  dyadic mesh; passage of the actual finite differences to limiting
  cosets, quotient-polynomial property, exact diagonal cancellation,
  uniqueness of the continuous fibre extensions and local decomposition
  with exactly the original pure-difference bound. Main endpoints
  `limit_fibre_bound`, `fibre_polynomial`, `dyadic_kernel_dense`,
  `exact_remainder`, `dyadic_local_polynomial`. The input function is
  arbitrary; the continuous fibre-extension family is a stated premise.
- `ArrayEstimate.lean`: explicit quantitative finite-array estimate
  `zero_initial_bound` from zero first m samples and bounded consecutive
  m-th differences (via telescoping and induction, no norm-equivalence
  premise); pure differences of actual products of linear factors vanish
  above their degree.
- `Interpolation.lean`: actual Lagrange basis and interpolants at any
  finite list of distinct nodes, exact interpolation, zero pure
  differences at the node count, and explicit pointwise coefficient error
  estimate.

- `GridUniqueness.lean`, `GridEstimate.lean`: zero pure polynomial
  sequences vanishing on even samples are zero on the fine mesh, actual
  indexed grid node sets, explicit uniform Lagrange coefficient majorant,
  and the full finite coarse/fine array error bound `even_array_bound`.
- `Refinement.lean`, `PolynomialLimit.lean`, `Reproduction.lean`:
  exact affine covariance of Lagrange interpolation, sequential
  continuity of polynomial interpolation, dyadic subdivisions and
  ray uniqueness, reproduction of lower-degree interpolation
  polynomials, and the actual normalized uniform one-cell refinement
  bound `refinement_bound`.
- `DyadicGrid.lean`: actual half-open cell index exists and is unique;
  fine cells are the two coarse children; normalized coordinates,
  coarse and child interpolants, and `grid_refinement`, the uniform
  one-level estimate on any cell with its sample window in the interval.
- `UniformLimit.lean`: actual geometric power convergence by the
  Archimedean/Bernoulli argument, exact telescoping geometric tails,
  Cauchy and limit-error estimates. On a sequentially complete field,
  `grid_uniform_limit` gives a locally uniform limit of the actual
  dyadic interpolants under geometric decay of the modulus and eventual
  sample-window containment; `grid_limit_agrees` proves the limit
  agrees with function values on every finer-grid node already included.

**Scope:** the exact coset argument (§2) conditional on the continuous
fibre extensions is proved. Substantial additional §1 machinery is
now internalized: full finite coarse/fine estimate, actual one-level
refinement and geometric uniform convergence of interpolants, exact
agreement on grid nodes, and continuous ordinary polynomial interpolation.
Remaining analytic work includes eventual sample-window containment on
interior compact intervals, continuity of the actual glued interpolants
and uniform limit, assembling one continuous extension per dense coset
on the full interval (with the dyadic kernel equality), global extension
of the local generalized polynomial, and the mixed Hölder product bound
(§3). Sequential completeness and geometric modulus decay are explicit
standard real-analysis properties, not custom axioms. No full original
Remark 5.2 claim is made yet.

## Verification

From this directory in Lean 4.36.0:
```sh
set -eu
export LEAN_PATH=.
for f in Discrete Difference Limits Cosets ArrayEstimate Interpolation GridUniqueness GridEstimate Refinement PolynomialLimit Reproduction DyadicGrid UniformLimit; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh UniformLimit
```
Endpoint `#print axioms` sets contain only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`, or subsets).
