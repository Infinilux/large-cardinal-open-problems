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

**Scope:** the exact finite combinatorial/Koszul-matrix reduction,
relative-to-ordinary cone-attachment comparison, and explicit finite
cutoff are kernel-verified in the concrete dual coordinate model.
The standard commutative-algebra identification of the completed
semigroup-ring associated graded with the monomial model, the
polynomial-ring Koszul free resolution computing Tor, and finite field
linear-algebra duality/rank-to-Betti interpretation are not internalized
in this Std development. Thus no claim that the entire ring-theoretic
Tor theorem or the additional characteristic-independence consequences
are internally verified. All combinatorial cutoff and signed-matrix
arguments themselves are proved.

## Verification
From this directory with Lean 4.36.0:
```sh
set -eu
export LEAN_PATH=.
for f in Semigroup Cutoff Filtration Boundary Relative Ordinary Monomial; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh Monomial
```
Printed endpoint axiom sets contain only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`, or subsets).
