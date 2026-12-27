# Actual finite graph-supported permutations

`CycleReversal.lean` extends the standalone `CirculationBound.lean`
with the Mathlib semantics of the finite graph law. The key endpoint
`ExcedanceVariance.ActualPermutations.paper_chromatic_bound` takes:

- a finite vertex type and a symmetric edge relation;
- a proper `k`-coloring with colors in `[0,k)`, for `k ≥ 3`;
- the paper's two **positive rational** weight parameters.

It constructs an injective rank refining the coloring. It proves that
four times the actual excedance variance minus fixed-point variance at
that rank is at most the expected sum of the ceiling-corrected caps over
cycles of length at least three. The variance is computed over all
`Equiv.Perm V`, using the graph-supported, cycle-count law with its
normalizing constant, not a separate abstract distribution.

For the covariance calculation, the kernel verifies actual permutation
involutions that reverse any prescribed collection of cycle supports.
These preserve support, graph incidence, and cycle type. Sign reversal
then cancels all off-diagonal terms in expectation. The file also proves
the direct pointwise relation between the excedance count and the signed
arc sum, and that a transposition contributes zero to the bound.

This is the quantitative bound in the rational-weight setting. The
file does not formalize real probability parameters or define the
minimization over all orders as a separate object. The existence of a
color-refining order below the stated cap gives the same cap on the
minimum. The classification of all minimizing orders is not addressed.

## Reproduce

Lean 4.36.0 and Mathlib v4.36.0 (commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
Place both Lean files in a directory supplied as `PROOF_DIR`, then
from the Mathlib checkout (with its dependencies built) run:

```sh
lake env bash -c '
  export LEAN_PATH="$PROOF_DIR:$LEAN_PATH"
  lean --root="$PROOF_DIR" --trust=0 -DwarningAsError=true \
    -o "$PROOF_DIR/CirculationBound.olean" "$PROOF_DIR/CirculationBound.lean"
  lean --root="$PROOF_DIR" --trust=0 -DwarningAsError=true "$PROOF_DIR/CycleReversal.lean"
'
```

The printed axioms on the principal endpoints are only `propext`,
`Classical.choice`, and `Quot.sound`.
