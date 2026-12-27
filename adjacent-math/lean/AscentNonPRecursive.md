# 0120 and 0121: non-P-recursiveness

The endpoint `SimultaneousPatterns.ascent_avoidance_not_PRecursive`
rules out every nonzero eventual polynomial-coefficient linear recurrence
for the exact sequence count. The coefficients are allowed to be real,
so this also rules out the usual rational-coefficient recurrences.

The proof avoids a formal-power-series or D-finite analytic library.
After dividing the count by n!, the sharp lower estimate and the coarse
upper estimate trap the sequence between every fixed factorial-power
decay and every fixed exponential decay. In a hypothetical recurrence,
choose the first index whose coefficient has maximal degree. Earlier
coefficient ratios are O(1/n); later ones are bounded. Scaling by a fixed
exponential makes the effect of later terms at most half the forward
tail maximum. Thus forward tail maxima would contract at a factorial
rate, contradicting the lower estimate. Closure under division by n!
is proved using explicit rising-factorial polynomials.

This finishes the non-P-recursiveness result. It does not claim the
sharp upper half of the paper's logarithmic estimate.

## Verification

Lean 4.36.0 and Mathlib v4.36.0. In a Mathlib checkout, set DIR to the
absolute folder with the Lean files and add it to LEAN_PATH:

```sh
export LEAN_PATH="$DIR${LEAN_PATH:+:$LEAN_PATH}"
for module in SimultaneousPatterns AscentLower AscentLogLower AscentCoarseUpper AscentLogCoarseUpper AscentNormalization AscentDecayBarrier AscentPolynomialBarrier; do
  lake env lean --root="$DIR" --trust=0 -DwarningAsError=true -o "$DIR/$module.olean" "$DIR/$module.lean" || exit 1
done
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true "$DIR/AscentNonPRecursive.lean"
```

The final axiom audit is `[propext, Classical.choice, Quot.sound]`.
