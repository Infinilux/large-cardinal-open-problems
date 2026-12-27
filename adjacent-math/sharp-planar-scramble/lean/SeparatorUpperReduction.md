# Separator-to-scramble upper bound

These Lean 4 modules verify the upper-bound reduction in
[`SharpPlanarScramble.md`](../../SharpPlanarScramble.md). They do **not**
formalize the geometric planar separator theorem or the planar bipartite
edge count. Both are explicit hypotheses.

- `SeparatorToScramble.lean`: defines an enumerated finite simple graph,
  walks, connected nonempty eggs, hitting sets, and actual edge deletion.
  The theorem `separator_order_bound` proves an upper bound
  2(r + |S|) from a vertex separator S leaving components of size at most
  r and the bound 2(|A| + |B|) on edges between disjoint A and B. If the
  small hitting-set alternative fails, it identifies two eggs in
  different surviving components and constructs the deleted edge list.
  It also checks that each egg remains connected after the deletion.
- `RecursiveSeparatorPruning.lean`: `recursive_small_components`
  recursively joins separators from two strictly smaller induced
  regions, with no edges between the two children. The recursion builds
  a single duplicate-free separator with small remaining components
  and verifies a given additive budget for its total cost.
- `SquareRootSeparatorBudget.lean`: `recursive_square_root_separator`
  supplies the budget for two-thirds-balanced splits costing at most
  c⌊√m⌋ at size m. The resulting separator has size at most
  10 c N / ⌊√r⌋ for r ≥ 100. Then `scramble_upper_cube_scale` applies the
  actual cut theorem with r = t² and N ≤ t³, giving order at most
  2(10c+1)t². Taking t as the larger of 10 and the ceiling of the cube
  root of N gives the intended exponent, conditional on the local
  balanced split and bipartite edge-count hypotheses.

The pinned Mathlib v4.36.0 does not supply either geometric hypothesis.
In particular, its graph-coloring file lists planar graphs only as future
work; its Kuratowski files concern ordered pairs and metric embeddings,
not graph planarity. The lower-bound drawing modules are independent of
these upper-bound hypotheses.

## Reproduce

In a built Mathlib v4.36.0 (commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) workspace using Lean 4.36.0,
set `src` to the absolute path to this source directory.

```sh
out="$(mktemp -d)"
lean --root="$src" --trust=0 -DwarningAsError=true \
  -o "$out/SeparatorToScramble.olean" "$src/SeparatorToScramble.lean"
lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean --root="$2" --trust=0 -DwarningAsError=true \
    -o "$1/RecursiveSeparatorPruning.olean" "$2/RecursiveSeparatorPruning.lean" &&
  lean --trust=0 -DwarningAsError=true "$2/SquareRootSeparatorBudget.lean"
' _ "$out" "$src"
```
