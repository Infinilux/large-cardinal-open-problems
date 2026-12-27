# Seed measure: complements and countable completeness

`KYSeedUltrafilter` derives the corrected `WIndexedUltra` interface for
the actual derived-seed set. Complement decisions only apply to subsets
of the index: the complement of a nonsubset that contains the index
could be empty while the nonsubset itself is not measured.
`GroundActualChoice` verifies this premise for each actual hit set.

`KYSeedCountable` derives `WCountablyComplete` for sequences that have
an actual graph in the same W. Internal Separation constructs the
bounded intersection. Its exact graph-based intersection formula is
transported by ordinary membership elementarity; every target natural
index is required to be the image of a source natural index. The seed
therefore belongs to the lifted intersection. This does not imply a
closure assertion about ambient sequences, nor does it build the
concrete measurable-ultrapower embedding.

Lean 4.36.0 strict checking; only standard axioms.
