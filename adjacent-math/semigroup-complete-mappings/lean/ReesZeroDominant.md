# Complete mappings in index-dominant Rees zero-matrix regimes

This formalizes Section 4 of the paper. The symbols and products
are those of the actual Rees zero-matrix semigroup defined in
`ReesZeroTransversal.lean`.

* `strictlyDominantColumn`: when the infinite column-index set
  is strictly larger than both the row-index set and the group,
  and every sandwich row has support, a complete mapping exists
  exactly when every neighborhood of a row index has full size.
  Support of the other sandwich dimension follows automatically.
* `strictlyDominantRow`: dual strict dominance criterion. The
  proof transports the inverse permutation through the opposite
  semigroup, with products checked in the correct order.
* `balancedWithSupportMatching`: for equally large infinite index
  sets, a support matching of full cardinality and nonempty rows
  and columns suffice. This is sufficient only, not a characterization
  of the general balanced case.

The sufficiency proof allocates disjoint full-cardinality subsets by
transfinite recursion, supplies a group structure on the smaller row
index set, and constructs actual equivalences by swapping two group
coordinates. The necessity proof injects the whole dominant index
into the admissible sources for each fixed index.

From the pinned Mathlib checkout (Lean/Mathlib v4.36.0), with the
two source files in the same proof directory:

```sh
export PROOF_DIR=/absolute/path/to/lean
lake env bash -c '
  cd "$PROOF_DIR"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --trust=0 -DwarningAsError=true -o ReesZeroTransversal.olean ReesZeroTransversal.lean
  lean --trust=0 -DwarningAsError=true ReesZeroDominant.lean
'
```
