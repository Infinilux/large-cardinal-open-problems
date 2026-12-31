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

**Scope:** actual cut equalities, representative-cut lower bound and
the complete upper-decomposition construction are kernel-verified.
The lower-decomposition construction (weighted centroids, distinct
representative attachments, pruning to an original-vertex tree)
and the optimum-width minimization are still to be formalized. Thus
the complete affine width equality has not yet been claimed as
internally verified; neither are the separate linear-width operations.
No custom axioms or sorry. Endpoint axioms are standard Lean only.

## Strict verification
```sh
set -eu
export LEAN_PATH=.
for f in CutMatching CloudGraph AffineCuts PacketBounds CutBounds TreeExpand; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean"
done
leanchecker --fresh TreeExpand
```
