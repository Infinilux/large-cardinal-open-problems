# Exact PCF chromatic threshold for 5-cycle bouquets

This formalizes the obstruction direction in
[`BranchDistanceAndGirth.md`](../paper/BranchDistanceAndGirth.md) for
an arbitrary positive number of 5-cycles glued at a single hub. There
are no other vertices or edges. Proper conflict-free coloring is defined
using actual simple-graph adjacency and exactly one neighbor of a
witness color.

- In any proposed four-coloring, the degree-two vertices force each
  petal's two neighbors of the hub to have equal colors. Every neighbor
  then has a second neighbor of the same color at the hub.
- In the exhibited five-coloring, each petal uses all five colors, and
  just one hub neighbor in the distinguished petal uses its witness
  color. The other petals use that color away from the hub.
- `BouquetPCF.bouquet_pcf_iff` proves existence of a PCF coloring with
  k colors exactly when k≥5, for every positive number of petals.

This does not formalize the graph-wide coloring sufficiency or the
high-girth subdivision argument elsewhere in the paper.

Lean 4.36.0 and Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
Compile from a built Mathlib workspace:
`lake env lean --trust=0 -DwarningAsError=true /absolute/path/BouquetPCF.lean`.
The endpoint uses only `propext`, `Classical.choice`, and `Quot.sound`.
