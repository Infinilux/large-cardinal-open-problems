# Exact small-order total clique-isolation numbers

This formalizes three ranges in Section 1 of
[`ConnectivityBounds.md`](../paper/ConnectivityBounds.md), using actual
Mathlib simple graphs. A total isolating set has an internal neighbor
for every selected vertex, and its closed neighborhood must intersect
every k-clique. The proof uses actual graph paths (including paths
confined to the vertices surviving a deletion) and the cardinality of
finite vertex sets.

For k ≥ 2 in a graph containing a k-clique, the following endpoints
prove both existence of a size-two total isolating set and that no
smaller total isolating set exists.

- `exact_two_small_order`: connected graphs of order at most 2k+1.
- `exact_two_vertex_connected`: l-vertex-connected graphs of order at
  most min(2k+l−1, 3k−1).
- `exact_two_minimum_degree`: connected graphs of minimum degree at
  least l and order at most k+l+1. The degree hypothesis is expressed
  equivalently as every closed neighborhood having size at least l+1.

`exact_zero_no_clique` gives zero when there is no k-clique, and
`complete_graph_attains_two` checks sharpness on complete graphs.
The two-edge-connected n = 2k+2 range and the later paper sections are
not part of this file.

## Reproduce

From a built Mathlib v4.36.0 workspace using Lean 4.36.0, run:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/ConnectivitySmallOrder.lean
```

Mathlib commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
All endpoint axioms are standard: `propext`, `Classical.choice`, and
`Quot.sound`.
