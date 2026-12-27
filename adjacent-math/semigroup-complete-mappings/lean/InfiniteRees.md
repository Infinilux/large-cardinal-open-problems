# Every infinite Rees matrix semigroup without zero (Lean 4)

Formalizes Section 1 of [the paper result](../paper/InfiniteReesAndPrincipalFactors.md).

`InfiniteRees.everyInfinite` produces a complete mapping of every infinite
Rees matrix semigroup without zero. The multiplication on actual
`Rees P` elements is associative, and a complete mapping consists of a
self-equivalence whose pointwise product map is bijective. No assumption
is imposed on the sandwich matrix, apart from its entries belonging to
the group.

* `infiniteGroup` proves the infinite group theorem by a well-ordered,
  three-coordinate back-and-forth. Each stage handles a row, column, or
  symbol, and its predecessor set has strictly smaller cardinality.
  Thus this proof also covers singular infinite group cardinalities.
* `liftGroup` transports a group complete mapping on each index fiber.
* In the remaining cases, one index absorbs a copy of the group by
  infinite cardinal arithmetic. After row or column normalization,
  the complete mapping simply swaps two group coordinates. Its product
  map is an explicit equivalence. This avoids importing a finite Rees
  mapping theorem.

This statement is the nonzero Rees subquestion, not the full
classification of Rees semigroups with zero.

Lean 4.36.0 and Mathlib v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842):

```sh
lake exe cache get Mathlib/Algebra/Group/Basic.lean Mathlib/SetTheory/Cardinal/Arithmetic.lean Mathlib/SetTheory/Ordinal/Basic.lean
lake env lean --trust=0 -DwarningAsError=true /absolute/path/InfiniteRees.lean
```
