# 0120 and 0121: coarse logarithmic upper estimate

The standalone counting lemma in AscentCoarseUpper.lean bounds the exact
count by the maximum tail power available after the binary prefix. The
Mathlib module AscentLogCoarseUpper.lean optimizes that bound and proves

    log a_(n+1) ≤ n (log n − log log n + 12)

whenever log n ≥ 4. This is enough for an entire exponential generating
function; it is weaker than the paper's sharp two log-log terms and is
not a formalization of the entire-function statement or non-P-recursiveness.

Lean 4.36.0, Mathlib v4.36.0. After building SimultaneousPatterns.olean
and AscentLower.olean by the commands in AscentLower.md:

```sh
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true -o "$DIR/AscentCoarseUpper.olean" "$DIR/AscentCoarseUpper.lean"
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true "$DIR/AscentLogCoarseUpper.lean"
```
