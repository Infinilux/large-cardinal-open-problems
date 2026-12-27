# Exact W lift from one external head filter

`chosenActualHigh` fixes the ground high generic J independently of F. Once an ordinary source generic F is supplied externally, `chosenActualProduct_ordinary` proves genericity on the exact unchanged target product F×J.

- `chosenActualLiftData` exposes the actual FirstOrder lift data; `chosenActualW_elementary` is the corresponding Mathlib membership-language elementary map between the exact source and target subclasses.
- `chosenActualWorlds_ZF` supplies full ZF for both of those evaluated models.
- `chosenActualLift_amenableOnName` supplies the source-W graph of the raw lift on any admitted source name. `chosenActualW_amenableOnSet` supplies the graph of the **same** elementary map on every actual source W object, without needing a particular name representation as input.
- `chosenActualW_val_eq` identifies the embedding's value with the FirstOrder lift used by the amenability theorem. `chosenActualTarget_in_source` places every member of the target in that same W.

No product generic, target-element formula, or admission of a graph is an extra premise. The ordinary head generic is still an external input; its existence inside the ambient source is not asserted. The measure/critical-point and bounded local collapse steps are separate.

Verified under Lean 4.36.0, `--trust=0 -DwarningAsError=true`. Audited axioms: `propext`, `Classical.choice`, `Quot.sound`.
