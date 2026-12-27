# Exact minimum-variance bound, including real weights

`CycleReversalScalar.lean` imports the unchanged `CycleReversal.lean`
and reuses its permutation switch involutions. It proves the covariance
calculation and the sharpened bound over any linearly ordered field.
In particular `paper_min_variance_bound_real` has positive real, not
rational, probability parameters.

Main endpoints in `ExcedanceVariance.ActualPermutationsScalar`:

- `variance_actual` computes four times the variance of the actual
  excedance count minus the fixed-point variance as the weighted sum of
  squared cycle circulations. Orthogonality comes from the verified
  cycle-switch action on actual permutations.
- `q_attained` verifies that the explicitly defined minimum `q` is
  attained by an injective vertex rank. The finite indexing uses
  pairwise comparison codes of total orders, not enumeration of
  unbounded integer labels.
- `paper_min_variance_bound` and `paper_min_variance_bound_real` show
  `q(G) ≤ Bₖ` from a proper coloring with `k ≥ 3`. The right-hand
  side literally groups by cycle length and uses the expected counts
  `Wₘ`, with weight normalization proved.
- `paper_chromatic_threshold` proves `min{k ≥ 3 : q(G) ≤ Bₖ} ≤ χ(G)`
  when `q(G)>0`, and verifies that this minimum is defined. The
  Lean argument excludes one and two colors directly.

The original core file `CirculationBound.lean` contains the exact
uniform-permutation K₄ strict improvement calculation. This module
does not classify all minimizing orders (the other part of the
source's Question 8.5).

## Reproduce

Use Lean 4.36.0 and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Set the exported shell
variable `PROOF_DIR` to an **absolute** directory containing the three
Lean files. From the Mathlib checkout with dependencies available:

```sh
lake env bash -c '
  set -e
  export LEAN_PATH="$PROOF_DIR:$LEAN_PATH"
  for module in CirculationBound CycleReversal; do
    lean --root="$PROOF_DIR" --trust=0 -DwarningAsError=true \
      -o "$PROOF_DIR/$module.olean" "$PROOF_DIR/$module.lean"
  done
  lean --root="$PROOF_DIR" --trust=0 -DwarningAsError=true \
    "$PROOF_DIR/CycleReversalScalar.lean"
'
```

The principal endpoints print only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`.
