# Uniform sharp-order burning bounds for strong products of paths

This formalizes the uniform-order theorem and exact volume lower bound in [SharpAsymptotic.md](../paper/SharpAsymptotic.md). For every positive integer (n,d), the minimum (b) length of a legal burning process on the actual graph (P_n^{\boxtimes d}) satisfies

```
n^d ≤ (2*b)^(d+1)
b^(d+1) ≤ 4^(d+1) * n^d
```

These are the exact integer-power form of ((1/2)n^{d/(d+1)}\le b\le4n^{d/(d+1)}). The constants hold simultaneously for all dimensions. The separate sharp fixed-dimension leading constant is not asserted by this batch.

- `GridGeometry.lean`: strong-product adjacency, exact identification of graph-metric balls with truncated coordinate cubes, and explicit finite enumerations for the full grid and the balls.
- `BurningSemantics.lean`: actual spread to adjacent vertices and legal ignitions, equality with the prescribed-radius ball cover, and a repair theorem when a prescribed source was already burned. Proves the exact sum-of-ball-volumes lower bound `burn_volume_lower`.
- `UniformOrder.lean`: actual tiled centers and their placement into an ignition schedule. Proves `uniform_schedule` (2s rounds whenever (n^d\le s^{d+1})) and `uniform_order_bounds` for the genuine minimum legal number.

## Check

Lean 4.36.0; no Mathlib. From this directory:

```sh
export LEAN_PATH=.
for m in GridGeometry BurningSemantics UniformOrder; do
  lean --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
```

Only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` occur in the printed theorem reports.
