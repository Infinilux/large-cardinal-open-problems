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

**Scope:** the paper's exact coset argument (§2), conditional only on the
continuous fibre extensions and a continuous nonnegative modulus with
value zero at zero (the intended power modulus is a special analytic
input), is verified; also a substantial part of the finite interpolation
machinery for §1. The actual existence of the continuous fibre extensions
from dyadic refinements and completeness, extension of the local
generalized polynomial to the whole line, and the mixed Hölder product
bound (§3, Whitney approximation/smooth decomposition/dyadic sums) are
not yet proved in this batch. The dyadic quotient is an explicit
surjective additive map killing all the dyadic grid meshes; its density
is proved, not assumed. No claim of a full resolution of Remark 5.2 yet.

## Verification

From this directory in Lean 4.36.0:
```sh
set -eu
export LEAN_PATH=.
for f in Discrete Difference Limits Cosets ArrayEstimate Interpolation; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh Interpolation
```
Endpoint `#print axioms` sets contain only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`, or subsets).
