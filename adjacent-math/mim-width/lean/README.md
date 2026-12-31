# Affine mim-width and related cut measures (ICALP 2026 §5)

Lean 4.36.0 / Std verification of the graph operation from
[AffineWidthOperation.md](../paper/AffineWidthOperation.md), for
Dupré la Tour–Lafond–Ndiaye's ordinary mim/omim/Omim/sim-width
operation questions.

- `CutMatching.lean`: actual finite graph and oriented cut-induced
  matching, with both independent-side flags, finite attained
  optima and complete-graph cut value.
- `CloudGraph.lean`: actual cloud/packet/layer vertices and adjacency,
  projection of within-layer matching from whole-cloud cuts, and
  distinct-packet lift of arbitrary matchings on the individual layers.
- `AffineCuts.lean`: total fibre count, affine sum of optimal layer
  values, exact whole-cloud cut equality, and lower affine bound for
  any cut admitting distinct intact packets on the assigned sides.
- `PacketBounds.lean`: actual split-packet induced matching even for
  sim, cloud-side counting, selection of s distinct full packets
  by actual finite list indices, sufficient one-third size estimate
  at r=6(sn+s).
- `CutBounds.lean`: isolated partial-packet and whole-packet cuts
  bounded by s, exact min/max transfer, lower representative-cut
  inequality for all four ordinary source measures.
- `TreeExpand.lean`: actual rooted binary decomposition, leaf
  substitution, valid leaf coverage with distinct leaves, explicit
  packet and cloud combs, classification of all resulting cuts,
  and `affine_upper_tree`, the full ordinary upper-decomposition
  construction for a nonempty-edge base graph (w≥1).

- `BalancedEdges.lean`: cloud leaf-weight/packet counts proven
  equal using actual distinct leaves, path-indexed subtrees, nested
  and disjoint cuts, constructive binary heavy descent to an edge
  with at least one-third weight on either side.
- `RepresentativeTree.lean`: chosen balanced edge for each original
  vertex, concrete attachment along edges and recursive pruning of
  enlarged leaves/empty branches, actual distinct/exhaustive
  representative labels and characterization of every surviving
  cluster.
- `LowerTree.lean`: one-third representative-side estimate for all
  path configurations, new-leaf cuts via a separating original
  edge, both small/large width cases and complete lower tree
  construction.
- `OrdinaryWidth.lean`: cut reversal symmetry, actual least bound
  over valid rooted binary decompositions, full affine equality and
  explicit packet/layer counts.
- `AffineOperation.lean`: distinct finite vertex enumeration and
  exact polynomial vertex count; zero/edgeless cases via the
  complete graph on two vertices; one data-valued operation
  (with executable finite edge test for decidable input adjacency)
  working for all four modes, exact threshold reduction.
  Main endpoints: `affine_operation_exact`,
  `executable_affine_exact` and `threshold_equivalence`.

**Scope:** **full ordinary affine graph-operation question**, for
mim, omim, Omim and sim-width, including arbitrary empty/edgeless
inputs, in the rooted binary branch-decomposition formulation.
The root is the subdivision of an unrooted ternary tree edge; the
extra full cluster has width zero and cut reversal symmetry is
proved. All mathematical arguments for the exact operation and
width equality are internal, with no external hypotheses or
custom axioms/sorry. The graph operation has an explicit
polynomial vertex count and executable finite construction;
complexity-theoretic NP-hardness class machinery is not formalized.
Separate linear-width variants in §§6–7 are not claimed here.

## Strict verification
```sh
set -eu
export LEAN_PATH=.
for f in CutMatching CloudGraph AffineCuts PacketBounds CutBounds TreeExpand BalancedEdges RepresentativeTree LowerTree OrdinaryWidth AffineOperation; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh AffineOperation
```
