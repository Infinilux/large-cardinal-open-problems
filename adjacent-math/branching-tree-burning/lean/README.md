# Branching-tree burning: sharp minimum/order formula

Paper candidate: [MinimumBurningNumber.md at main 9941617](https://github.com/Infinilux/xiaoti-kuangzuo/blob/9941617b03a04a992982cd2f52d1c8aea7531114/adjacent-math/branching-tree-burning/paper/MinimumBurningNumber.md), answering the minimum and inverse-order subquestion of Jansson–Kulamarva–Murakami–Verhulst, §5.

Lean 4.36.0, Std only (no external dependencies). Compile in this directory:
```bash
export LEAN_PATH=.
for m in PrefixTree TreeCounting UpperBound BurningCore FullGraph SharpBall Glue Assembly SharpWitness Pruning BurningProcess GraphRepresentation GeneralBranching RankedTree LabelledGraph ExactGraphBurning ExtremalMinimum; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean"
done
leanchecker --fresh ExtremalMinimum
```

- `PrefixTree`: actual finite prefix-closed rooted tree, graph paths and exact distance.
- `TreeCounting`: adjacency degree, parent/child counts, finite fiber sums, layer and ball upper bounds.
- `UpperBound`: roots of induced forests, at most one root per ball, exact degree sum on a vertex subset; the paper's complement estimate follows from these counts without assuming a contraction identity.
- `BurningCore`: actual augmented graph (attach (k-d(v)) private leaves per core vertex), graph shortest-path metric, move positive ignitions from leaves, trim their radii, at most one uncovered attached leaf from the unique radius-zero center. The deficiency hypothesis is discharged from the actual cover.
- `FullGraph`: finite vertex enumeration without duplicates, all degrees 1 or k, graph connected by shortest paths and acyclic by the maximal-height forest property; exact order identity. Closed formula for B_j.

- `SharpBall`: construct actual full k-regular balls rooted at a boundary vertex, exact finite sphere and volume counts, interior and boundary degrees.
- `Glue`: actual fresh-branch grafting preserves old vertices, graph distances within the embedded ball, exact degrees and cardinalities.
- `Assembly`: attach balls in chains and at prescribed slots; only slot multiplicities increase old degrees, every new vertex belongs to the specified trimmed ball.
- `SharpWitness`: construct the auxiliary path and exact degree-deficit slots, attach every radius exactly once, discharge actual cover via core and leaf coverage, and attain the upper bound with a concrete finite graph.
- `Pruning`: remove a terminal core vertex (keeping it as a leaf in the expanded graph); the covering schedule is projected via a nonexpansive surjection. Induction reaches each smaller positive core order.

Upper bound endpoint `full_burning_order_upper`: for every such finite core, k≥3, t≥2, any cover of the augmented graph with the radii 0,...,t−1 used exactly once has order at most
`(k−1)(Σ_{j=0}^{t−2} B_j + floor((t−2)/(k−2))) + 2`, with `B_j = 1 + k((k−1)^j−1)/(k−2)`.
No custom axioms, no sorry; `#print axioms` reports only standard Lean axioms.

Main exact endpoints:
- `exact_maximum_order`: sharp maximum order for a t-round ball cover.
- `burning_size_iff`: for k≥3, t≥2 and m≥1, a core of size m admits such a cover if and only if m≤M_k(t).
- `burning_vertex_order_iff`: the same exact criterion for expanded graphs of order (k−1)m+2.

## General finite graph and chronological ignition

- `BurningProcess`: chronological legal ignition, early termination, proof that an arbitrary ball cover can be legally repaired, and reverse reduction.
- `GraphRepresentation`: for any finite undirected simple graph with unique simple paths between vertices (the standard tree characterization), choose the root-to-vertex paths, prove their prefix representation preserves adjacency and degree. For a k-branching tree, extract the induced tree on degree-k vertices, prove every leaf has a unique internal neighbor (except the order-two component), and count the attached leaves.
- `GeneralBranching`: explicit bijection between arbitrary graph vertices and the augmented prefix-core representation; adjacency and order preservation.
- `RankedTree`, `LabelledGraph`: encode the constructed finite augmented graph with natural-number labels, prove unique simple paths using height and uniqueness of a lower neighbor, preserve degree and order.
- `ExactGraphBurning`: graph-walk-based chronological burning; transfer legal runs across the explicit graph isomorphisms in both directions. `general_burning_order_iff` states the formula using arbitrary finite k-branching trees and legal at-most-t burning.
- `ExtremalMinimum`: strict monotonicity of M, the least integer threshold, exact burning number at the extremal order, and the order-two exception. Main endpoints `general_minimum_formula`, `general_exact_maximum`, `two_vertex_exact`.

**Scope:** the paper candidate's minimum/inverse-order subquestions for k≥3 are fully proved with standard finite-tree characterization and chronological propagation, including every admissible order m≥1 and the exceptional order two. No custom axioms or sorry. The known k=2 path formula and separate maximum-burning-number conjecture are not claimed as new or included in this development.
