# Alternating Tverberg, Question 3: a fully verified linear bound

The endpoint AlternatingTverberg.alternating_common_point_32 proves the
intersection of the alternating color convex hulls whenever N ≥ 32dr for
positive d and r. Its companion ordered_rainbow_common_point_32 allows
arbitrary ordered disjoint rainbow blocks. The input orientation condition is
that every maximal ordered minor of homogeneous point coordinates has one
common strict sign. The orientation factor simply chooses which sign.

The proof formalizes finite affine separation, the determinant obstruction
to d+2 strict alternating signs, independent finite product probabilities,
and the 1/32 block event. A finite grid contains the cutoffs 4/|u| for all
nonzero normalized scalars in the problem. Its telescoping atom masses give
exact tails at those cutoffs, the truncated second-moment bound, and fair
sign-flip symmetry. There is no assumed random law, analytic integration,
or assumed Cauchy stability in the end-to-end theorem. The argument allows
zero evaluations at points outside successful pairs. This formalization
does not claim the sharper paper constant 24 or the tolerant bound.

## Verification

Lean 4.36.0, Mathlib v4.36.0. In the Mathlib checkout set DIR to the
absolute path of this source folder, and BUILD to a writable folder:

```sh
mkdir -p "$BUILD"
export LEAN_PATH="$BUILD${LEAN_PATH:+:$LEAN_PATH}"
for module in AlternationGeometry TverbergSeparation TverbergFiniteProbability HeavyTailGrid TverbergBlockProbability TverbergComposition; do
  lake env lean --root="$DIR" --trust=0 -DwarningAsError=true -o "$BUILD/$module.olean" "$DIR/$module.lean" || exit 1
done
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true "$DIR/Tverberg32.lean"
```

The final theorem uses only propext, Classical.choice, and Quot.sound.
