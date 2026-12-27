# Fixed confidence sets supporting all finite periods (Lean 4)

Formalization of `adjacent-math/set-based-opinion/paper/AllPeriodsWithTwoStubbornAgents.md`.

* `ThueMorse.lean`: exact digit recurrence, overlap- and cube-freeness, and
  absence of square prefixes.
* `TMCycle.lean`: rotations, four-digit bounds, isolation from very long
  cyclic words, and the exact time evolution of the rotation.
* `BinaryReal.lean`: the real number represented by an infinite binary
  stream, together with a quantitative bound on agreement of digits.
* `OpinionPeriods.lean`: the full three-agent confidence-filtered
  arithmetic mean, with two stubborn agents at 0 and 1. The open and
  closed cases each give one fixed, bounded, symmetric confidence set
  containing a neighborhood of zero. For every prescribed least period
  m ≥ 2 only the initial opinion of agent 0 changes.

From a compatible mathlib 4.36.0 checkout with Lean on PATH:

```sh
export LEAN_PATH="/absolute/path/to/sol-opinion"
for m in ThueMorse TMCycle BinaryReal OpinionPeriods; do
  lake env lean --root="$LEAN_PATH" --trust=0 -DwarningAsError=true \
    -o "$LEAN_PATH/$m.olean" "$LEAN_PATH/$m.lean" || exit 1
done
```

The final theorem statements are `FixedConfidence.fixed_open_all_periods`
and `FixedConfidence.fixed_closed_all_periods`. The top-level file uses
`#print axioms` on both.
