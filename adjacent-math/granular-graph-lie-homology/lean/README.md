# Cycle granularity: verified weight-cube cancellation

Source: Hanlon–Moon–Park Conjecture 6.3; [candidate paper proof](https://github.com/Infinilux/xiaoti-kuangzuo/blob/9c5b14aefae8707dba48c4e0a2065a72fac1f628/adjacent-math/granular-graph-lie-homology/paper/CyclesAreGranular.md).

Lean 4.36.0 with Std only:
```bash
export LEAN_PATH=.
for m in AdditiveCancellation SignedCube WeightCube MixedElimination Grading ReducedCoordinates Collapse CollapseDegree CollapseDifferential LocalTransition TwistEquivalence ShortenedComplex FirstPair IndependentPath PathConcentration CubeSlices UniformCycle UpperPair DualPath DualConcentration DualCycle Rotation CycleStructure MixedCycles CycleConcentration; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$m.olean" "$m.lean"
done
leanchecker --fresh CycleConcentration
```

- `AdditiveCancellation`: abstract abelian coefficient group, additive coordinate maps, square-zero differential and contracting pair. Projection and exact correspondence of cycle representatives and boundary primitives.
- `SignedCube`: actual exterior sign, finite sum differential for any interval-convex Boolean cube, pairwise signed cancellation proves d²=0 over every coefficient additive group.
- `WeightCube`: incident-edge weight constraints, convexity, actual cycle edge/vertex weight predicate, unique residual vertex indicators, cases 0–3.
- `MixedElimination`: classification of the four admissible local patterns, concrete unit pivot homotopy, H²=0 and HDH=H for the actual signed differential.
- `Grading`: degree of edge masks, degree changes under removal/addition, validity support, homogeneous reduced representative including homogeneous boundary primitive.
- `ReducedCoordinates`: U vanishes on reduced vectors, L is determined by the B coordinate, A/B coordinates injectively determine the reduced supported vector.
- `Collapse`, `CollapseDegree`: explicit shortening/expansion maps for B and A, validity iff shortened constraints, local admissibility of intermediate U if both B/A allowed, fixed degree shift and exterior parity.
- `CollapseDifferential`: exact exterior term sign and compressed differential with remaining local first-bit term.

- `LocalTransition`, `TwistEquivalence`, `ShortenedComplex`: identify the remaining local first-bit differential, implement exterior parity conjugation and surjective reconstruction, prove the reduced complex's signed coordinate maps commute with the actual differentials. Main endpoint `shortened_vanishing_iff`: exact vanishing equivalence for one mixed-neighbor cancellation and one-degree shift.
- `FirstPair`, `IndependentPath`, `PathConcentration`: actual first-vertex contraction of the path independence cube; exact three-position recurrence and base cases, homogeneous vanishing concentration for every path length.
- `CubeSlices`, `UniformCycle`: actual two-coordinate-slice argument on the differential, zero-endpoint link identification and full homogeneous concentration for every uniform type-1 cycle of length at least three.

- `UpperPair`: actual projection and quotient for a first-bit contractible pair on an upward-closed set of coordinates.
- `DualPath`, `DualConcentration`, `DualCycle`: uniform type-2 path/cycle concentration directly via shifted path reduction and the two-slice exact argument (no external duality assumption).
- `Rotation`: explicit cyclic coordinate bijection, exterior sign correction, chain map and degreewise vanishing equivalence.
- `CycleStructure`, `MixedCycles`, `CycleConcentration`: rotate an arbitrary mixed type pattern to a 1→2 pivot, identify all shortened constraints, treat cycles of length one and two, and use strong induction to prove `cyclic_12_concentration`, for every cyclic type-1/type-2 weight vector and every coefficient additive group.

No sorry or custom axioms; coefficient group parameterized by standard additive identities. **Not yet the full original Conjecture 6.3:** arbitrary mixed cyclic weight masks with every weight 1 or 2 are completely covered. Forced weights 0 or 3 and nonrealizable weights, path-weight concentration or source path theorem bridge, and the original graph Lie exterior differential/sign normalization remain.
