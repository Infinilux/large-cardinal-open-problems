# 0120 and 0121: sharp logarithmic asymptotic

The counting proof formalizes the lossless transfer-script code and its
piecewise entropy estimate, with actual cutoff and error constants.

- AscentUpperResources.lean proves exact marker/length accounting and the
  two global budgets.
- AscentUpperCoding.lean records complete scripts without duplicates and
  proves their packet encoding is injective.
- AscentPacketCard.lean counts each fixed-shape fiber. Its stars-and-bars
  argument maps the nonnegative gap list to a strictly increasing list
  and then to a finite subset. The endpoint original_sharp_code_upper
  relates this finite count to the original avoidance problem.
- AscentSharpEnvelope.lean proves the uniform log bound on the remaining
  descent and skipped-zero factors.
- AscentSharpUpper.lean joins that upper bound with the verified lower bound.
  The endpoint original_count_sharp_log_asymptotic states that eventually

      |log a_n - (n log n - 2n log log n)| ≤ 52 n.

The separate non-P-recursiveness proof does not rely on this upper half.

## Verification

Lean 4.36.0, Mathlib v4.36.0. The prerequisites are SimultaneousPatterns.lean,
AscentLower.lean, AscentLogLower.lean, AscentCoarseUpper.lean,
AscentLogCoarseUpper.lean, and AscentNormalization.lean, already built as
described in AscentNonPRecursive.md. Build the new modules from the Mathlib
checkout with DIR set to the absolute source folder:

```sh
export LEAN_PATH="$DIR${LEAN_PATH:+:$LEAN_PATH}"
for module in AscentUpperResources AscentUpperCoding AscentPacketCard AscentSharpEnvelope; do
  lake env lean --root="$DIR" --trust=0 -DwarningAsError=true -o "$DIR/$module.olean" "$DIR/$module.lean" || exit 1
done
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true "$DIR/AscentSharpUpper.lean"
```
