# Grid-fan scramble lower bound (Lean 4.36.0)

Formalizes the explicit graph and lower-bound construction in
[`SharpPlanarScramble.md`](../../SharpPlanarScramble.md). There are (k) distinct
(k\times k) grids, a hub, and (k) two-edge spokes per top-row vertex, with
distinct intermediate vertices.

- `grid_fan_construction`: an exhaustive, duplicate-free vertex list has
  (2k^3+1) vertices. Both a hitting list for all eggs and any edge-deletion
  list separating two eggs have length at least (k\lceil k/2\rceil).
  Eggs are the connected subsets of a grid with enough distinct top-row
  vertices. The proof constructs the untouched-row/untouched-columns egg and
  counts one edge per disjoint length-two spoke. `Reach` is the actual
  reachability relation after deletion.
- `no_loops`, `edge_unique`: the graph has neither loops nor duplicate edge
  identifiers for the same unordered endpoints.
- `coords_injective`, `unit_layer`, `layer_coherence`,
  `no_vertex_in_interior`, `disjoint_open_edges`: the straight-line drawing
  uses integer vertices, integral unit horizontal intervals, and edges
  between consecutive integer heights. Within a strip, the ordering of the
  two endpoints is coherent, so linear interpolation preserves their order.
  The last two theorems certify nonintersection for all rational points
  in homogeneous integer coordinates. The ordered-strip certificate also
  gives the usual real-plane drawing by the same linear-interpolation
  argument; this file does not import a topological graph-planarity API.

This module does not formalize the planar separator upper bound, padding to
all sizes, or the maximal-planar extension.

```sh
lean --trust=0 -DwarningAsError=true GridFanLowerBound.lean
```

The printed endpoint axioms are limited to Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.
