# Parity orientations on C₃ □ C_q for every q≥3

The unified endpoint `ParityOrientation.TorusCoordinates.all_sizes` in
`TorusAllSizes.lean` proves the original classification for every q≥3:
a topological vertex order inducing the requested parity orientation exists
exactly when the number of odd targets is even and there are two distinct
even targets, except for the six whole-row/column even sets at q=3.

The directed-relation endpoint `torus_orientation_classification` checks
every edge, the actual incoming-arc count, and acyclicity for q≥4.
`TorusThree.orientation_three_iff` checks the same semantics at q=3.
`TorusAllSizes` identifies the two vertex encodings, transfers their
actual adjacency and parity conditions, and counts the even vertices
consistently.

## Coverage

- `DualCritical`: proves dual-critical flexibility directly by removing
  the last vertex and prepending it instead when its target is even.
- `TorusInsertion`, `TorusCoordinates`, and `TorusStep`: verify inserting
  two full columns, with the actual expanded torus adjacency including
  the wraparound edges. Old parities are unchanged and the six new
  vertices are odd. Deleted vertices away from the splice are allowed.
- `TorusBaseCases`: checks the seven residual dual-critical orders,
  the explicit q=5 column-clique order, and their claimed usable splits.
- `TorusClique`, `TorusRotation`: complete the whole-column-even family
  for every odd q≥5, with cyclic relabeling of the marked column.
- `TorusEven`, `TorusEvenFinish`, `TorusEvenAny`, `TorusNecessary`: complete
  general even q, prove the full-torus degree and edge count, and derive
  both necessary parity/source/sink constraints for every q≥4.
- `TorusDoubleParity`, `TorusDoubleGrowth`, `TorusArcs`, `TorusNormalize`:
  normalize arbitrary nonadjacent even vertices, independently grow the
  left odd arc and right even arc, and build a dual-critical residual
  order for every such pair. The final parity transfer counts toggles
  with cancellation at common neighbors.
- `TorusClassification`: proves the remaining clique/non-clique
  dichotomy and combines all q≥4 cases. `TorusOrientation` identifies the
  actual directed incoming edges and acyclicity of the constructed orders.

This is a finite ordered-graph formalization in core Lean 4.36.0,
without Mathlib or assumptions of the paper's cited theorems. The full
q≥4 argument is uniform in q; kernel computations check only explicit
finite base orders and finite local data.

## Reproduce

Run from the directory containing these extension Lean files and the existing `TorusThree.lean`:

```sh
set -e
export LEAN_PATH="$PWD"
for m in TorusThree DualCritical TorusInsertion TorusCoordinates TorusBaseCases TorusStep TorusClique TorusRotation TorusEven TorusEvenFinish TorusEvenAny TorusNecessary TorusDoubleParity TorusDoubleGrowth TorusArcs TorusNormalize TorusClassification TorusOrientation TorusAllSizes; do
  lean --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
```
