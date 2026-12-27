# Preparatory collapse (paper §6)

`KYCollapsePoset` implements partial functions of graph cardinality at most
κ, proves closure for descending sequences of length at most κ, and proves
domain/range density and surjectivity of the generic union under its stated
genericity hypotheses. It imports `KYClosedDecision`, which proves the
transfinite construction deciding the entire short sequence on a dense
set, and states explicitly the ground-model and semantic inputs to
interpreting this as no new short sequences in an extension. Independent
`KYMeasurePreservation` verifies the coding and preservation of the same
normal, nonprincipal κ-complete measure when there are no new subsets of κ.

These are not a construction of the forcing extension as a model of ZFC.
The genericity, forcing interpretation and ground-model inputs are explicit.
All modules use only standard Lean axioms and pass
`lean --trust=0 -DwarningAsError=true` with Lean and Mathlib 4.36.0.
