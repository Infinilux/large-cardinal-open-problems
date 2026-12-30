# Numerical semigroup tangent cone Betti numbers (Moscariello–Sammartano Problem 1)

Lean 4.36.0 / Std formalization of the discrete and homological core of
[the candidate paper proof](../paper/TangentConeSimplicialHomology.md).
No custom axioms or sorry. Uses actual integer-indexed positive generators,
finite words, exact factorization order, signed augmented simplicial
boundary and monomial Koszul matrices.

- `Semigroup.lean`: numerical-generator interface (smallest generator
  m, all others strictly larger), actual finite factorization enumeration,
  executable maximum order and witness/upper-bound proofs.
- `Cutoff.lean`: explicit integer deficits, remove smallest generators,
  construct minimum residue representatives, prove strict deficit reduction
  by deleting a repeated prefix-residue cycle, finite pigeonhole length
  at most m-1, and exact order stabilization
  `order_stable` for s ≥ (m-1)g_max.
- `Filtration.lean`: actual ordered squarefree faces, downward and nested
  filtration complexes, active relative faces, cone criterion at vertex
  0 beyond the explicit cutoff and both finite grading bounds.
- `Boundary.lean`: actual signed augmented boundary and cancellation of
  its square; explicit wedge basis and monomial variable action,
  `wedge_good_iff` and `koszul_relative_boundary` identify the signed
  Koszul bidegree matrix with the relative augmented matrix, including
  the empty face and zero products.
- `Relative.lean`: actual dual coordinate relative differential,
  square-zero, evaluation of the relative signed-list matrix, and
  contracting homotopy beyond the finite cutoff. No homological vanishing
  premise for the cone is used.
- `Ordinary.lean`: actual union of outer faces with cone over the inner
  faces using a fresh apex; base/cone boundary formula. Explicit
  cocycle inclusion, relative representative of each ordinary class,
  and reflection of exactness; the void and empty-face distinctions
  are retained through the face predicates.
- `Monomial.lean`: actual graded monomial basis multiplication (unit,
  commutativity, associativity, degree preservation), minimal generators
  identify the variable action, actual factorization-support criterion,
  homogeneous cutoff exactness; combined endpoint
  `tangent_cone_bidegree_core`.

- `Cohomology.lean`: actual degree-indexed relative and ordinary cocycle
  quotients modulo coboundaries, explicit mutually inverse maps and
  exactness of homogeneous primitives (including the augmentation).
- `Series.lean`, `Graded.lean`, `SeriesRing.lean`: actual semigroup formal
  power series as coefficient functions with finite convolution at each
  exponent. Prove associativity, commutativity over commutative
  coefficients, unit and distributivity, and closure of the semigroup
  support. The order filtration equals the finite sums of products of
  exactly d generator monomials times semigroup series
  (`filtered_idealPower`); the exact-degree coefficient quotient is
  precisely the quotient modulo the next ideal power
  (`graded_quotient_iff`). Each piece has the finite monomial expansion
  and its multiplication, including the action of every minimal
  generator, is the actual initial form of convolution.
- `LinearCohomology.lean`: addition and scalar multiplication descend
  to both actual quotients and commute with the inverse comparison.
- `PolynomialKoszul.lean`: actual polynomial exponent/wedge multidegree
  bijection, multiplication by the deleted variable yields the signed
  simplex boundary, exact nonzero-multidegree **dual** components by an
  explicit simplex contraction, and the zero multidegree consists of
  exactly the scalar empty wedge.
- `FiniteCohomology.lean`: explicit finite list of the 2^(e+1) possible
  ordered faces; actual ordinary cohomology quotients are trivial
  above the uniform semigroup cutoff or outside the degree bounds.

**Scope:** the exact finite combinatorial/Koszul-matrix reduction,
relative-to-ordinary cohomology quotient comparison (linear over
coefficients), finite cutoff, and completed semigroup series
associated-graded description are kernel-verified in concrete
coordinate models. The polynomial Koszul multidegree matrices and their
dual exactness are also verified. The remaining standard links are the
finite-dimensional field rank/homology-cohomology duality, realization
of the polynomial complex as a free resolution and its identification
with Tor, and passage from quotient dimensions to Betti numbers.
Thus no claim that the entire ring-theoretic Tor theorem or the
additional characteristic-independence/excess consequences are
internally verified; no theorem equivalent to the desired Betti
formula is assumed.

## Verification
From this directory with Lean 4.36.0:
```sh
set -eu
export LEAN_PATH=.
for f in Semigroup Cutoff Filtration Boundary Relative Ordinary Monomial Cohomology Series Graded SeriesRing LinearCohomology PolynomialKoszul FiniteCohomology; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh FiniteCohomology
```
Printed endpoint axiom sets contain only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`, or subsets).
