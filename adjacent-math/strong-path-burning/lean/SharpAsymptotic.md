# Sharp fixed-dimensional leading constant

This completes the fixed-dimensional asymptotic theorem of [the paper proof](../paper/SharpAsymptotic.md), supplementing the uniform-order result in [README.md](README.md).

- `SlabPacking.lean`: allocates different available radius slots to the individual boxes of successive truncated slabs. If the combined slab width reaches the side length of the grid, it proves that the constructed prescribed schedule burns the entire graph and can be repaired to legal ignitions.
- `SlabEstimates.lean`: bounds the slab floor and ceiling losses with explicit integer inequalities. Equal-size groups give a quantitative criterion guaranteeing that the slabs cover. The power-sum estimate uses a telescoping discrete derivative comparison.
- `SharpAsymptotic.lean`: `fixed_dimension_sharp` proves the **full two-sided sharp leading asymptotic**, expressed without real roots or a numerical approximation. For each fixed dimension (d=e+1>0), the leading index (s=s(n)) is the least integer satisfying ((d+1)n^d\le 2^d s^{d+1}), hence (s=\lceil ((d+1)/2^d)^{1/(d+1)}n^{d/(d+1)}\rceil). For every positive integer precision (K), eventually the actual minimum legal burning number (b=b(n)) satisfies (s\le b+1) and (K b\le(K+1)s). Since (s\to\infty), this gives (b\sim ((d+1)/2^d)^{1/(d+1)}n^{d/(d+1)}).

The finite estimates and all quantified thresholds are verified in the standard library. This is a formalization of the retained proof; the paper records that the mathematical result was already solved.

## Reproduce

Put these three Lean modules beside the earlier burning modules and run with Lean 4.36.0, no Mathlib:

```sh
export LEAN_PATH=.
for m in GridGeometry BurningSemantics UniformOrder SharperLower SlabPacking SlabEstimates SharpAsymptotic; do
  lean --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
```

Only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` occur in the printed theorem reports.
