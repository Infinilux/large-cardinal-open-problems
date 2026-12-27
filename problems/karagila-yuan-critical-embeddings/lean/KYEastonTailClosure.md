# Actual Easton-tail closure, Karagila–Yuan §2

This module uses the actual partial-bit conditions in `KYLocalCohen.lean` and the actual Easton condition in `KYEastonCohen.lean`. It does not take closure of local unions or support unions as a premise.

* `unionBits` takes the union of the assigned bits. Pairwise agreement is derived from a common stronger member of the directed family. `support_unionBits` proves the exact union formula for partial domains.
* `unionBits_small` proves the domain bound from regularity of the local cardinal and the cardinality of the index family. In `exists_easton_tail_union`, a coordinate at α above κ has the regular size bound α⁺. Taking the two local indexing types of size α⁺ recovers the specific `Add(α⁺, ω × α⁺)` application.
* `eastonBounded_iUnion_tail` proves the support bound explicitly. At a regular cutoff δ>κ, choose one bound below δ for each condition, and the supremum of the at-most-κ bounds stays below δ. At a cutoff δ≤κ all tail coordinates are above it, so the requirement is vacuous. Thus the proof does not omit the small cutoffs.
* `exists_easton_tail_ordinal_lb` specializes to genuinely ordinal-indexed decreasing chains of size at most κ, and `exists_easton_tail_ordinal_lb_below` handles the base condition and the empty chain. `exists_easton_tail_generic` connects the actual closure result to `UniformSupportTail` and yields a forcing filter meeting every member of the supplied ordinal enumeration.

The model-specific factorization of the ultrapower forcing, proof that its internal tail is this particular Easton product, the closure/coding transfer between the ground universe and the ultrapower, and the symmetric lifting/amenability theorem remain separate. The designated dense family and its enumeration are explicit inputs to the set-sized order theorem.

Verification: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Compile `KYLocalCohen`, `KYEastonCohen`, and `UniformSupportTail` first, with their oleans on `LEAN_PATH`, and run:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/KYEastonTailClosure.lean
```

The announced theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.
