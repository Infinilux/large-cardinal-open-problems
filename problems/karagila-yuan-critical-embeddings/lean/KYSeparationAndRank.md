# Separation and rank of the choice graphs

`KYSeparation.lean` constructs a name by refining the original entries
to conditions forcing a formula, preserving a common support from the
finitely many parameter names. Once this explicit name is admitted by
the ground, the resulting valuation is the exact internal subset.
`KYLosForcingBridge.lean` connects this to the syntax used by the
internal ultrapower modules. `KYPowerSets.lean` then uses normalized
subset names bounded by a single ground set of potential entry codes.

`KYRankGraph.lean` proves that a graph of Kuratowski pairs whose
coordinates have rank below a limit κ has rank at most κ. In particular,
for a family of rank at most κ, any existing choice graph in W is
already in the rank-≤κ domain. This is the rank bound needed when the
non-choice statement is used in V_(κ+1) (§§4–5); it does not assert
internal existence of a choice graph or elementary transfer to a
particular target.

Lean 4.36.0 strict compilation uses only the standard Lean axioms.
