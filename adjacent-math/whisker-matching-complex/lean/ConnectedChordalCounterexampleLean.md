# Connected chordal whisker counterexample

This formalizes the explicit example in
[`ConnectedChordalCounterexample.md`](../paper/ConnectedChordalCounterexample.md):
two triangles joined by one bridge, then one leaf attached to every
original vertex, with matching size q = 4.

- `WhiskerLink.lean` constructs the actual `SimpleGraph`s on six and
  twelve vertices. It checks that the twelve-vertex graph has exactly
  the old edges and the one specified leaf edge per original vertex.
  The matching catalogue is proved complete from a general sublist/
  permutation argument; the finite link computation is checked by Lean
  without a native oracle. The resulting link consists exactly of the
  subsets of {a,b}, {a,c}, {d,e}, and {d,f}.
- `ConnectedChordalCore.lean` proves connectivity by actual paths and
  chordality for every injectively listed cycle of length at least four.
  The finite perfect-elimination check is connected to the cycle
  statement by taking the minimum-ranked vertex on an arbitrary cycle.
- `WhiskerHomologyObstruction.lean` relates catalogued matchings to
  pairs of adjacent vertices with disjoint endpoints independently of
  the catalogue. It constructs the pure **seven**-skeleton and checks
  its link at the six-original-vertex face. This link is still the
  disjoint union of the two three-vertex paths. Over any field, the
  0-chain a−d has augmentation zero but is not in the span of genuine
  edge boundaries: summing its coefficients on the first triangle
  gives one, while that sum vanishes on every edge boundary.

The main endpoints are
`WhiskerMatching.connected_chordal_homology_counterexample`
and `WhiskerMatching.fails_sequential_cm_zero_test`. They give the
explicit counterexample to the **homological sequential-Cohen–Macaulay
criterion**: a positive-dimensional link in a pure skeleton has nonzero
reduced H₀. The general equivalence of the homological characterization
and the module-theoretic definition is not re-proved here.

## Reproduce

Use Lean 4.36.0 and Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). From a built Mathlib
workspace with `src` set to the absolute source directory:

```sh
out="$(mktemp -d)"
lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean --root="$2" --trust=0 -DwarningAsError=true \
    -o "$1/WhiskerLink.olean" "$2/WhiskerLink.lean" &&
  lean --root="$2" --trust=0 -DwarningAsError=true \
    -o "$1/ConnectedChordalCore.olean" "$2/ConnectedChordalCore.lean" &&
  lean --trust=0 -DwarningAsError=true "$2/WhiskerHomologyObstruction.lean"
' _ "$out" "$src"
```

The printed endpoint axioms are only the standard
`propext`, `Classical.choice` and `Quot.sound`.
