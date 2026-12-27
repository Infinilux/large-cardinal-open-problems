# Two-edge-connected small-order extension

This supplement finishes the n ≤ 2k+2 small-order extension in Section 1
of [`ConnectivityBounds.md`](../paper/ConnectivityBounds.md).
If k ≥ 3 and the graph contains a k-clique, the total k-clique
isolation number is exactly two. When it contains no k-clique the
ordinary exact-zero theorem applies. The endpoint is
`TotalCliqueIsolation.exact_two_two_edge_connected`.

The no-bridge assumption is expressed directly: deleting the specified
undirected edge leaves the graph connected. The proof extracts crossing
edges from actual walks, uses the deletion assumption to rule out the
unique-bridge split, and proves the surviving k-clique characterizations
using set inclusion and exact cardinality. No external sharpness theorem
is assumed. Complete-graph sharpness of the isolation number is recorded
in `ConnectivitySmallOrder.lean`.

This finishes the small-order statements, not the larger-order values,
infinite families, or asymptotic statements in later paper sections.

## Reproduce

Use Lean 4.36.0 and Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). From a built Mathlib
workspace, let `src` be the absolute directory of the Lean files:

```sh
out="$(mktemp -d)"
lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean --root="$2" --trust=0 -DwarningAsError=true \
    -o "$1/ConnectivitySmallOrder.olean" "$2/ConnectivitySmallOrder.lean" &&
  lean --trust=0 -DwarningAsError=true "$2/TwoEdgeConnectedSmallOrder.lean"
' _ "$out" "$src"
```

The endpoint uses only standard Lean axioms: `propext`,
`Classical.choice`, and `Quot.sound`.
