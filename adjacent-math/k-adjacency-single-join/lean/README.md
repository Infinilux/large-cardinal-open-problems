# Eleven-vertex adjacency-generator counterexample

[Original paper, Remark 7.4](https://arxiv.org/html/2612.29991v1#S7): does an eleven-vertex graph give excess greater than three for 4-adjacency dimension after adjoining one universal vertex?

`ElevenVertex.lean` answers this existence subquestion affirmatively. It defines ordinary finite simple graphs, the three-valued adjacency distance, generator subsets and the minimum-size property. The graph from the accompanying manuscript has exact dimension 8, and its join has exact dimension 12. The lower bound 8 follows from two disjoint separating sets, and the lower bound 12 from four mandatory separating sets covering every vertex. All finite certificates are proved by kernel-reduced `decide`, not native evaluation or an external search.

The endpoint is `SingleVertexJoin.remark_7_4`. It does not formalize the paper's exclusion of smaller orders, nor the separate exact-excess and uniform-linear-bound questions.

With Lean 4.36.0:
```sh
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o ElevenVertex.olean ElevenVertex.lean
LEAN_PATH=. leanchecker --fresh ElevenVertex
```

The endpoint's axiom audit lists only `propext` and `Quot.sound`.

## Uniform linear bounds (both values of k)

`LinearBounds.lean` proves the other linear-constant question of Remark 7.4 for arbitrary finite simple graphs, including disconnected graphs. It reuses the generator and exact-dimension definitions in `ElevenVertex.lean`.

* `repair_four`, `dimension_four`: upper bound d + max(4, 1 + floor(d/2)).
* `repair_five`, `dimension_five`: upper bound d + max(5, 3 + floor((d−2)/3)).
* `remark_7_4_linear_four`: 2e ≤ 3d + 4 (constant d₄ = 2).
* `remark_7_4_linear_five`: 3e ≤ 4d + 9 (constant d₅ = 3).

Here d and e are the actual minimum k-adjacency generator cardinalities of the original graph and of the one-vertex join. The repair theorems work with every generator, not just minimum ones. Proof ingredients include disjoint packing of deficient two-sets for k=4, classification of intersecting deficient triples for k=5, outside-vertex repairs shared by several inside vertices, and a bounded choice-free finite-list repair operation. The linear-bound endpoints assume a nonempty original graph as in the question. No finite graph enumeration or hypothesized bound is used for these universal results.

With Lean 4.36.0:

```sh
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o ElevenVertex.olean ElevenVertex.lean
LEAN_PATH=. lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o LinearBounds.olean LinearBounds.lean
LEAN_PATH=. leanchecker --fresh LinearBounds
```

The separate exact-value question for E₄(s) still requires the lower construction of source Theorem 7.2 and the small-size classification to be verified. The upper bound above covers its universal-inequality side. The four endpoints of LinearBounds use only propext, Classical.choice and Quot.sound.

## Exact excess for all s ≥ 8, and s = 5

`ExactLarge.lean` verifies the original paper's H₄,r construction at every r ≥ 4. An explicit row/column encoding into Fin(3r) and four distinguishing landmarks for every pair establish the generator of size 2r. Each row of the joined graph is mandatory using a distinguishing set of size four. In conjunction with the upper bound, this proves the exact dimensions 2r and 3r+1, not merely a lower-bound estimate. `exact_excess_large` states the exact value 1+floor(s/2) for every s ≥ 8 as a universal upper bound and an attained maximum. `no_small_basis` proves the nonempty family is infeasible for s < 5.

`SmallExcess.lean` verifies all three explicit lower witnesses from the companion small-excess paper, including their exact dimensions 5/6, 6/8, and 7/10. It also proves `Small.exact_excess_five` by a new short double-counting argument: six vertices have fifteen pairs requiring four witnesses each; a single landmark has at most one zero among the six distances, and distinguishes at most eleven pairs (the 3^6 ternary profiles are checked with kernel `decide`). Thus five landmarks cannot generate a graph of order six or larger.

The **only remaining portions** of the E₄(s) exact-value question are the universal upper bounds at s=6 and 7. The finite certificates in the companion C++ proof for these two sizes have not yet been formalized. No claim of their Lean verification is made.

Reproduce all files in dependency order (Lean 4.36.0):

```sh
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o ElevenVertex.olean ElevenVertex.lean
for f in LinearBounds ExactLarge SmallExcess; do
  LEAN_PATH=. lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean" || exit 1
done
LEAN_PATH=. leanchecker --fresh SmallExcess
```

The new endpoints have only standard Lean axioms. No custom axioms, native evaluation, or sorry.
