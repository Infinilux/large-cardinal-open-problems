# Ulam anticodes at diameter n−2 (Lean 4)

This formalizes the complete second endpoint of
`adjacent-math/ulam-anticodes/paper/ExtremeDiameters.md`.
It does not claim the general diameter-one classification when n > 3.

A permutation assigns a position to each symbol. Its Ulam distance from
another permutation is n minus the largest retained alphabet with identical
relative symbol order. The lifted-ball predicate uses exactly the same
relative-order criterion on the complement of the free alphabet.

* `UlamCore.lean`: actual Ulam distance, characterization of reverse pairs,
  cardinal bound, and exact equality characterization by reverse selectors.
* `UlamLifted.lean`: positive-radius lifted balls miss both members of
  an explicit reverse pair; radius-zero balls are pair-order cylinders at
  this endpoint. Thus a selector is outside all lifted balls precisely
  when it is not such a cylinder.
* `UlamExtremal.lean`: noncylinder selectors for n=3 and n≥4, establishing
  sharpness at n!/2 and the complete extremal classification.

Reproduce from a Mathlib checkout (checked with Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```sh
export LEAN_PATH="/absolute/path/to/sol-ulam"
for m in UlamCore UlamLifted UlamExtremal; do
  lake env lean --root="$LEAN_PATH" --trust=0 -DwarningAsError=true \
    -o "$LEAN_PATH/$m.olean" "$LEAN_PATH/$m.lean" || exit 1
done
```

The exported results are `UlamEndpoint.exact_outside_endpoint` and
`UlamEndpoint.classification_outside_endpoint` (n≥3).
