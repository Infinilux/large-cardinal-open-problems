# Complete mapping with no complete mappings of the principal factors

Formalizes the failure of necessity in Section 2 of
[the paper result](../paper/InfiniteReesAndPrincipalFactors.md).
`PrincipalFactorCounterexample.counterexample` proves the following facts
for the actual commutative semigroup on ℤ × Bool:

* The semigroup is infinite and satisfies the unique two-sided
  inverse property of inverse semigroups.
* Its two maps `alpha` and `x ↦ x * alpha x` are bijections,
  with explicitly defined inverses.
* Its principal ideals are the sets of elements at levels below a
  given integer, so the Green J-classes are exactly the levels.
* Each principal factor is a copy of the two-element group with
  a zero adjoined, with an explicit product-preserving equivalence.
  No such factor has a complete mapping.

This is a finite-principal-factor counterexample to necessity, not
a classification of all infinite semigroups or Rees zero-matrix semigroups.

Run with Lean 4.36.0 and Mathlib v4.36.0:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/PrincipalFactorCounterexample.lean
```
