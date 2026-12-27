# Exact dense families in the ground normal ultrapower

`KYGroundTailDense.lean` uses the actual transitive collapse from `KYGroundGermClosure`.

- `liftedTail` and `liftedProjection` are the collapses of, respectively, the sequence of ranges and the sequence of actual Kuratowski projection graphs for the ground coordinate truncations. `liftedProjection_onto` derives their set membership, functionality, and onto property from these definitions; no projection graph is assumed admitted.
- `actual_subset_code` cuts an arbitrary representative of an actual internal subset of j(P) to P at each coordinate. `actual_projection_subset_injection` pulls all internal tail subsets back into internal subsets of j(P) by first-order Separation. These yield an injection into κ-indexed maps to the ground P powerset.
- `actual_dense_card_enum` enumerates **all** collapsed-M subsets of the actual lifted tail that are dense below the fixed base condition in the given order, at ordinal length θ≤κ⁺. Only the upper bound |P|≤κ and 2^κ=κ⁺ are used. Each enumeration entry is an actual model member, not a trace selected externally. `actual_dense_enum_prefixes` puts each proper prefix in M; `actual_chain_coded` covers the descending recursion chain itself.
- `actual_dense_generic` constructs a filter meeting all those dense sets. Its remaining premises are a supplied typed identification with the intended tail order and the closure of internally coded short chains therein. This module does not assert the head or action identification needed for the symmetric lift.

`KYGroundDirectTail.lean` independently proves the local-to-global lower bound for the reduced order. At coordinate α, the actual typed Easton tail above α can close every directed family indexed below α. For any external chain of size ≤κ, normality supplies a double diagonal intersection on which all pairs of representatives with index below α are coherent at α. Taking a directed union coordinatewise then gives a global lower bound in the reduced order. The chain need not have an order-preserving enumeration into κ. This route needs no presupposed transitive target closure; matching its reduced order to the coded condition order is a separate step.

Both files verified under Lean 4.36.0 with `--trust=0 -DwarningAsError=true`. All audited axiom sets are `propext`, `Classical.choice`, `Quot.sound`.
