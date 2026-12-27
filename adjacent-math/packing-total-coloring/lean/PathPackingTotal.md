# Packing total chromatic numbers of paths

This formalizes the finite-path computation in [PathsAndInfiniteFamilies.md](../paper/PathsAndInfiniteFamilies.md). The period-54 witness comes from [EightColorCycleSemigroup.md](../paper/EightColorCycleSemigroup.md).

`PathPackingTotal.colorable_classification` decides packing total colorability for every finite path and every palette size. The exact minima are:

| Path vertices | Minimum colors |
| ---: | ---: |
| 1 | 1 |
| 2 | 3 |
| 3 | 4 |
| 4–5 | 5 |
| 6–7 | 6 |
| 8–13 | 7 |
| ≥14 | 8 |

The graph is modeled with its actual vertices and edges. The proof identifies adjacency in the total graph with index gaps of one or two. A closed periodic word gives the eight-color upper bound. Kernel-checked finite searches and witnesses decide all smaller palettes. There are no admitted results or native computation axioms. The separate statement about infinitely many connected graphs is not formalized in this file.

From the repository root, with Lean 4.36.0 on PATH:

```sh
lean -j1 -M3000 --trust=0 -DwarningAsError=true adjacent-math/packing-total-coloring/lean/PathPackingTotal.lean
```

Only Lean Std is needed. Serial checking controls memory.
