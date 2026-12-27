# Exact packing total threshold for finite paths

Source: [PathsAndInfiniteFamilies.md](../paper/PathsAndInfiniteFamilies.md), with the period-54 witness from [EightColorCycleSemigroup.md](../paper/EightColorCycleSemigroup.md).

`PathPackingTotal.lean` uses actual vertex/edge adjacency of a path and its total graph. It proves that every finite path admits eight colors, that a path admits seven colors exactly when it has fewer than fourteen vertices, and hence that every path with at least fourteen vertices has packing total chromatic number exactly eight. The low-palette values for shorter paths and the separate infinite-family theorem are not asserted here.

The 7-color lower bound follows from a kernel-checked exhaustive Boolean certificate using seven countdown timers, proved equivalent to the forbidden-gap search. The 8-color upper bound is a cyclic wrap-around check extended to arbitrary path lengths. Neither certificate invokes a native oracle or external computation axiom.

From the repository root, with Lean 4.36.0 on PATH:

```sh
lean -j1 -M2100 --trust=0 -DwarningAsError=true adjacent-math/packing-total-coloring/lean/PathPackingTotal.lean
```

Only Lean Std is needed. Serial checking controls memory; one verification used `-M2100` and took about 2 minutes 20 seconds.
