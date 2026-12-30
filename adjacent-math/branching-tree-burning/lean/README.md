# Branching-tree burning: verified upper bound

Paper candidate: [MinimumBurningNumber.md at main 9941617](https://github.com/Infinilux/xiaoti-kuangzuo/blob/9941617b03a04a992982cd2f52d1c8aea7531114/adjacent-math/branching-tree-burning/paper/MinimumBurningNumber.md), answering the minimum and inverse-order subquestion of Jansson–Kulamarva–Murakami–Verhulst, §5.

Lean 4.36.0, Std only (no external dependencies). Compile in this directory:
```bash
export LEAN_PATH=.
for m in PrefixTree TreeCounting UpperBound BurningCore FullGraph; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean"
done
leanchecker --fresh FullGraph
```

- `PrefixTree`: actual finite prefix-closed rooted tree, graph paths and exact distance.
- `TreeCounting`: adjacency degree, parent/child counts, finite fiber sums, layer and ball upper bounds.
- `UpperBound`: roots of induced forests, at most one root per ball, exact degree sum on a vertex subset; the paper's complement estimate follows from these counts without assuming a contraction identity.
- `BurningCore`: actual augmented graph (attach (k-d(v)) private leaves per core vertex), graph shortest-path metric, move positive ignitions from leaves, trim their radii, at most one uncovered attached leaf from the unique radius-zero center. The deficiency hypothesis is discharged from the actual cover.
- `FullGraph`: finite vertex enumeration without duplicates, all degrees 1 or k, graph connected by shortest paths and acyclic by the maximal-height forest property; exact order identity. Closed formula for B_j.

Main endpoint `full_burning_order_upper`: for every such finite core, k≥3, t≥2, any cover of the augmented graph with the radii 0,...,t−1 used exactly once has order at most
`(k−1)(Σ_{j=0}^{t−2} B_j + floor((t−2)/(k−2))) + 2`, with `B_j = 1 + k((k−1)^j−1)/(k−2)`.
No custom axioms, no sorry; `#print axioms` reports only standard Lean axioms.

**Scope:** Section 1 upper bound for the explicit rooted-core representation, including actual graph and ball-cover hypotheses. Full minimum/inverse theorem still requires the sharp extremal construction in §2 and subtree pruning in §3, the general graph-to-rooted-core representation and the burning-process/ball-cover equivalence if working from arbitrary graph/process definitions. Not claimed complete.
