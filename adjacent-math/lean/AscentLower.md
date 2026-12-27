# 0120 and 0121: lower logarithmic asymptotic

These modules complement `SimultaneousPatterns.lean`:

- `AscentLower.lean` proves `original_count_block_lower`: if
  `2 ≤ r` and `B*w ≤ r-2`, the exact sequence count at
  `2*r+1+t*(B+3)+pad` is at least `(w^B)^t`. The proof counts transitions
  with multiplicity, verifies the whole recurrent block, and connects it
  to the exact count for the original pattern-avoidance family.
- `AscentLogLower.lean` uses this explicit finite bound to prove
  `original_count_log_lower_eventually`: for all sufficiently large `n`,
  `log aₙ ≥ n log n − 2n log log n − (11 + log 8)n`.
  It uses width `⌊n/(4(log n)²)⌋` and `⌊log n⌋` middle ascents per block.

This formalizes the **lower** half of the paper's logarithmic asymptotic.
The upper bound and non-P-recursiveness are separate and not claimed here.

Lean 4.36.0 and Mathlib v4.36.0. From a Mathlib checkout, with DIR set to the
absolute directory of these Lean files:

```sh
export LEAN_PATH="$DIR${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true -o "$DIR/SimultaneousPatterns.olean" "$DIR/SimultaneousPatterns.lean"
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true -o "$DIR/AscentLower.olean" "$DIR/AscentLower.lean"
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true "$DIR/AscentLogLower.lean"
```
