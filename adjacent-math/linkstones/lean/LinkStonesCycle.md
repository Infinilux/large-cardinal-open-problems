# Exact LinkStones outcomes on cycle graphs

A fully semantic specialization of Section 2 of
[`BlockAndCactusGraphs.md`](../paper/BlockAndCactusGraphs.md), covering
all finite simple cycles of order at least three, not a bounded test.

- The empty-board first move occupies one arbitrary vertex, as prescribed
  in the game. Subsequent moves occupy any nonempty subset of unoccupied
  vertices already adjacent to an occupied vertex.
- Every reachable position after the first move has a single unoccupied
  cyclic arc (possibly empty). Legal moves remove exactly one endpoint,
  or both if they are distinct. The proof checks both directions using
  actual modular adjacency in the cycle.
- `LinkStonesCycle.reachable_win_iff`: after the opening, the player to
  move wins exactly when the number of unoccupied vertices is not
  divisible by three.
- `LinkStonesCycle.first_wins_iff`: from the empty board, the first player
  wins exactly when the cycle order is 1 modulo 3.

This does not formalize the general block-graph/private-vertex
characterization or the algorithm for multiple clique or cycle blocks.

## Reproduce

Use Lean 4.36.0 and Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). From a built Mathlib
workspace, run `lake env lean --trust=0 -DwarningAsError=true /absolute/path/LinkStonesCycle.lean`.

Both endpoints print only `propext`, `Classical.choice`, and `Quot.sound`.
