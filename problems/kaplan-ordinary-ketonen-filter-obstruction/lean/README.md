# Kaplan §3: diagonal capture for ordinary ultrafilter traces

Source: [Kaplan, arXiv:2512.12835v1, p. 11, final remark of §3](https://arxiv.org/pdf/2512.12835v1#page=11).
Repository proof: [PaperProof.md](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/problems/kaplan-ordinary-ketonen-filter-obstruction/PaperProof.md).

`DiagonalCapture.lean` proves the diagonal-intersection core in terms of explicit proper filters, ordinary ultrafilters, small-index completeness, normal diagonal intersection and a seed-partition transfer rule.

- `capture_of_intersection` and `intersection_of_capture`: partition capture is equivalent to completeness for the indicated index type.
- `ground_capture`: a single positive diagonal intersection simultaneously captures the chosen cells for all tuples, using only completeness of fibers of the tuple-maximum map.
- `finite_iteration_capture`: all three cases of a finite critical-interval partition (base, singleton, and represented interval).
- `extension_exact_trace`: a proper extension preserves the precise trace if complements are preserved.
- `no_proper_trace_filter`: no proper-filter witness exists given ultrafilter extension, the preceding completeness conclusion, and the source's prohibition of a complete witness.

Scope: this is a genuine filter/diagonal proof with the finite-iteration map and seed transfer hypotheses explicit. It does not construct the transitive ultrapower/forcing models, prove their small-fiber or elementary-transfer hypotheses from the large-cardinal axioms, or formalize the source's original Ketonen incomparability theorem. In a set-type model the partitions are Lean functions; internal versus external model completeness still needs the actual model interface. The original set Z conjecture is therefore a conditional endpoint, not a complete Lean proof of the forcing statement.

Verification (Lean 4.36.0, Std):
```sh
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o DiagonalCapture.olean DiagonalCapture.lean
LEAN_PATH=. leanchecker --fresh DiagonalCapture
```
All audited endpoints use only standard Lean axioms; no sorry or custom axioms.
