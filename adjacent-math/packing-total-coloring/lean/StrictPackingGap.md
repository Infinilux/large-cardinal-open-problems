## Strict gap between vertex and total packing colorings

[StrictPackingGap.lean](StrictPackingGap.lean) formalizes the complete representative-element proof from [StrictVertexTotalGap.md](../paper/StrictVertexTotalGap.md). For any undirected loopless graph with an edge, a packing total coloring with k colors produces a vertex packing coloring with k−1 colors, including when isolated vertices are present. For nonempty graphs with finite minimum palettes, those minima are equal exactly when the graph has no edges. Graphs are presented by the two endpoints of each edge; this also allows parallel edges.

Check with `lean -j1 --trust=0 -DwarningAsError=true adjacent-math/packing-total-coloring/lean/StrictPackingGap.lean`.
