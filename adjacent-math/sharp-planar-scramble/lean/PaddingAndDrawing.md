# All-size planar grid-fan lower bound in Lean

These extensions build on [GridFanLowerBound.lean](GridFanLowerBound.lean).
They check the paper's lower bound for **every integer N ≥ 17**, not just
vertex counts of the form 2k³+1.

- `GridFanPadding.lean` adds N−(2k³+1) leaves at the hub. In the padded
  graph it checks simplicity, the exact count of all vertices, the
  connected original eggs, and preservation of the hitting and genuine
  edge-deletion lower bounds. The numerical constant is explicit:
  N² ≤ 365 M³ for M = k⌈k/2⌉.
- `GridFanOrderedDrawing.lean` realizes the padded graph by straight
  segments over **any linearly ordered ring**, hence in particular over
  the reals. The old drawing uses nonnegative integer heights, and the
  new leaf vertices are at height −1 with distinct x-coordinates. The
  proof applies to all scalar parameters 0 < t < 1: distinct vertices
  have distinct positions, no vertex is in an open segment, and no
  two distinct edge interiors meet.
- The combined endpoint is
  `PlanarScramble.GridFan.Padding.planar_scramble_lower_all_sizes`.
  Planarity is represented by the explicit straight-line geometry
  above, not by an imported topological planarity predicate.

This proves the lower-bound half. The planar separator upper bound and
the maximal-planar completion assertion are not included.

## Reproduce

Use Lean 4.36.0 and Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). With `src` the absolute
path to this directory, run from a built Mathlib Lake workspace:

```sh
out="$(mktemp -d)"
lean --root="$src" --trust=0 -DwarningAsError=true \
  -o "$out/GridFanLowerBound.olean" "$src/GridFanLowerBound.lean"
LEAN_PATH="$out" lean --root="$src" --trust=0 -DwarningAsError=true \
  -o "$out/GridFanPadding.olean" "$src/GridFanPadding.lean"
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean --trust=0 -DwarningAsError=true "$2"' \
  _ "$out" "$src/GridFanOrderedDrawing.lean"
```

The combined theorem prints only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`. No `sorry` and no native oracle
are used.
