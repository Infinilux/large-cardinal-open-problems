# Actual Easton tail preorder and generic

`KYGroundMatchedTail.lean` connects the direct lower-bound theorem to the actual collapsed tail condition set.

* `encodedTail` and `decodedTail` identify its conditions with coordinate tail representatives up to the normal measure: decoding encoded representatives agrees almost everywhere, and encoding the decoded representative recovers exactly the original collapsed condition.
* `codedTailPreorder` puts the actual coordinate reduced order on that literal collapsed set (not the default ambient inclusion order of ZF-set subtypes). `codedTailLeGraph_spec` proves the order relation itself has an M-owned exact Kuratowski graph, given by collapsing the coordinate order graphs.
* `codedTail_ordinal_closure` derives closure on this actual preorder for all external ordinal chains of size at most κ. `codedEastonTail_generic` constructs a filter meeting every M-owned dense subset in the actual Easton tail. The essential hypotheses are a regular ground Easton cutoff family and uncountable stages, the normal measure and κ-completeness, the coordinate tail bijections from the selected ground projection's ranges, the original ground forcing size bound |P|≤κ, and 2^κ=κ⁺. It does not assume target closure, an externally specified global order identification, or a dense enumeration.

This result alone does not identify the ground-order prefix and bounded-support action under the full lifted embedding. Supplying the actual ground projection codes and connecting the head and symmetry data remain distinct interfaces.

Lean 4.36.0 strict `--trust=0 -DwarningAsError=true`, exits 0 with only `propext`, `Classical.choice`, and `Quot.sound`.
