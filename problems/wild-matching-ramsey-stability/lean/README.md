# Lean verification: wild-matching Ramsey stability

`TwoLayer.lean` formalizes the construction in [the proof draft](../paper/TriangularCoreStability.md), §2:

- `wild_perfect`: the vertical pairs are a perfect matching.
- `two_layer`: for any nonbipartite, matching-immune graph, a coloring avoiding an ordinary monochromatic copy yields a two-layer coloring avoiding a usable monochromatic copy, with one additional color. Copies are injective edge-preserving maps, not induced copies.
- `triangle_two_layer`: proves both graph hypotheses directly for the triangle and applies the general construction.
- `triangular_core_bound`: combines the three indicated numerical inequalities in §4 into the exact integer form of the lower Ramsey bound.

The construction is verified for arbitrary vertex and color types. This checks the core of Lemma 2 and the numerical combination, not the finite cardinality conversion to Ramsey numbers, the core-pruning argument of Lemma 3, the Ramsey recurrence, or the asymptotic limit. No claim that Conjecture 2.2 as a whole is formalized is made.

Lean 4.36.0, Std only:

```sh
lean problems/wild-matching-ramsey-stability/lean/TwoLayer.lean
```

The reported axiom dependencies are standard Lean `propext` and `Quot.sound`; there is no `sorryAx` or new axiom.
