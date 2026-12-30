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

- `Gluing.lean`: actual continuity of the piecewise Lagrange grid
  interpolants, including seams where both adjacent polynomials take the
  exact same original sample value, and continuity of a controlled
  uniform limit.
- `FibreExtension.lean`: eventual containment of all sample windows on
  any compact segment internal to the open interval; local continuous
  extensions with exact dyadic-node agreement; patch agreement on
  overlaps and assembly into one continuous extension on each dense
  coset. `full_local_decomposition` removes the preceding batch's
  continuous-extension premise.
- `GlobalPolynomial.lean`: signed-step reversal, true radial dyadic
  interpolation and stabilization, gluing of radial ordinary polynomials
  by dyadic ray uniqueness, construction of a global generalized
  polynomial agreeing with the local one, and proof of all global pure
  difference equations.
- `Polarization.lean`: explicit Djoković polarization argument using
  two-parameter differences, proving pure-to-mixed vanishing for all
  functions without an external identity.
- `DyadicQuotient.lean`: the actual additive quotient by dyadic rational
  multiples, its IntModule instance and exact kernel/surjection, and
  `global_decomposition` proving the first original subquestion:
  arbitrary f decomposes on the open interval as the restriction of a
  genuine global generalized polynomial (pure and mixed differences
  vanish) plus a continuous r satisfying exactly the original bound.
- `MixedScales.lean`: actual uniform two-sided geometric tail sum,
  retaining one factor of a normalized product, passage of the estimate
  to the convergent mixed differences (`mixed_from_smoothing`).

**Scope:** the first (decomposition) question in the homogeneous
finite-difference formulation is verified for a sequentially complete
Archimedean ordered field and a modulus with the stated continuity and
dyadic-geometric decay properties. These are standard real-field and
power-modulus properties (not custom axioms); a real-rpow library
instantiation is not internalized. In particular no assumption of
continuous fibre extensions, global polynomial extension, quotient
existence, or pure-to-mixed identity remains. The mixed product bound
(second question) is still partial: the per-scale derivative/product
estimate and convergent Whitney smooth approximation construction of §3
are analytic inputs to the now fully verified scale summation and mixed
limit theorem. No claim of having verified that full second question.

## Verification

From this directory in Lean 4.36.0:
```sh
set -eu
export LEAN_PATH=.
for f in Discrete Difference Limits Cosets ArrayEstimate Interpolation GridUniqueness GridEstimate Refinement PolynomialLimit Reproduction DyadicGrid UniformLimit Gluing FibreExtension GlobalPolynomial Polarization DyadicQuotient MixedScales; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh MixedScales
```
Endpoint `#print axioms` sets contain only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`, or subsets).
