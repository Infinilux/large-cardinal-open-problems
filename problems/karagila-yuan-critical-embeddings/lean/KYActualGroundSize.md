# Exact ground forcing size

`forcingCode_card_le`: every canonical condition has rank below the inaccessible κ, so the literal condition set is a subset of Vκ. Mathlib's `card_vonNeumann` and `IsInaccessible.preBeth_ord` give |Vκ|=κ. The same upper bound holds for the actual typed `GroundCondition` via its bijective canonical code (`forcingCode_equiv`).

Strictly verified with Lean 4.36.0, `--trust=0 -DwarningAsError=true`, only `propext`, `Classical.choice`, `Quot.sound`.
