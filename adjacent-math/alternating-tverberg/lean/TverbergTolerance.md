# Alternating Tverberg: tolerant extension of the 32dr bound

AlternatingTverberg.alternating_tolerant_32 proves that whenever
N ≥ (32d+t)r, the r cyclic color hulls have a common point after removal
of any t or fewer vertices. The related ordered_rainbow_tolerant_32 theorem
requires 32d+t ordered rainbow blocks rather than cyclic coloring.

Every removed vertex meets at most one of the disjoint ordered blocks, so
at least 32d blocks survive. The proof uses the inherited increasing order
on the remaining points, applies the independently verified 32dr theorem
there, and takes inclusions of the surviving color hulls. This is a
tolerance extension of the same Question 3 solution, not an independent
open-problem count.

Build the prerequisites from Tverberg32.md, emitting Tverberg32.olean into
BUILD with the same strict flags. Then run from the Mathlib checkout:

```sh
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true "$DIR/TverbergTolerance.lean"
```

The exit was 0, with axioms propext, Classical.choice, and Quot.sound only.
