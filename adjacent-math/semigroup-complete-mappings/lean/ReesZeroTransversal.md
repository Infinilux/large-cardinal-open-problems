# Complete mappings in the group-dominant Rees zero-matrix regime

`ReesZeroTransversal.maximalGroup` formalizes Section 3 of the paper:
for nonempty row/column index sets of cardinal at most that of an
infinite group, a Rees zero-matrix semigroup has a complete mapping if
and only if every sandwich row and column has a nonzero entry.

The file defines the actual associative multiplication with an
absorbing zero. It proves that a complete mapping fixes zero and
gives a bijection/multiplication matching on the nonzero cells, and
conversely. The general back-and-forth matching theorem adds each
demand with two fresh coordinates and works also for singular cardinals.

Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

```sh
lake env lean --trust=0 -DwarningAsError=true ReesZeroTransversal.lean
```
