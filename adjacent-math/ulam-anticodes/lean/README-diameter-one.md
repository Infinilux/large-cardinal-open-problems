# Ulam anticodes at diameter one (Lean 4)

This continues the existing diameter n−2 modules and verifies the first
endpoint of `adjacent-math/ulam-anticodes/paper/ExtremeDiameters.md`.
The alphabet has positive size; the zero-symbol situation is not included
in the paper's small-size claim here.

* `UlamOneBase.lean`: actual deletion distance at most one is exactly
  agreement after removal of some symbol, equivalently inversions whose
  symmetric difference is a star. Relabeling and basic inversion-order
  properties are explicit.
* `UlamOneStars.lean`: common centers for all-small families and the exact
  three-edge pattern forced by differing multi-edge centers.
* `UlamOneGeometry.lean`: the three vertices must be consecutive, and no
  fourth distinct permutation can be compatible.
* `UlamOneClassification.lean`: the exact iff classification using
  rotations of a consecutive block of three ranks, represented by their
  pairwise order comparisons. The update from graph language to actual
  metric and lifted-ball predicates is proved.
* `UlamOneExtremal.lean`: explicit rotations from adjacent transpositions,
  sharp size three for n≥3, and no eligible family for 1≤n≤2.

With Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
run from the mathlib checkout:

```sh
export LEAN_PATH="/absolute/path/to/sol-ulam"
for m in UlamCore UlamLifted UlamExtremal UlamOneBase UlamOneStars \
  UlamOneGeometry UlamOneClassification UlamOneExtremal; do
  lake env lean --root="$LEAN_PATH" --trust=0 -DwarningAsError=true \
    -o "$LEAN_PATH/$m.olean" "$LEAN_PATH/$m.lean" || exit 1
done
```
