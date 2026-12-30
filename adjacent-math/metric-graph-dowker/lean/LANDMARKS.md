# OP1.4: landmark homotopy equivalence and weight stability

Source: [Aksoy et al., Seven open problems in applied combinatorics, OP1.4(i),(ii)](https://arxiv.org/pdf/2303.11464#page=8), and the repository's [candidate paper proof](https://github.com/Infinilux/xiaoti-kuangzuo/blob/9941617b03a04a992982cd2f52d1c8aea7531114/adjacent-math/metric-graph-dowker/paper/LandmarkHomotopyAndWeightStability.md).

* `LandmarkRealization.lean`: actual finite geometric barycentric realizations over an ordered field, support is exactly a common-witness simplex. Explicit pushforward of barycentric coordinates, preserving total mass and simplex witnesses, and a common-witness linear interpolation of each composite to the identity. The maps and joint homotopies carry explicit uniform Lipschitz constants in the coordinate sup metric. The endpoint `witness_homotopy_equivalence` constructs actual continuous homotopy inverses, not just homology equivalence.
* `LandmarkMetric.lean`: the metric gap criterion and same-radius net sufficient condition in OP1.4(ii), with the triangle-inequality proof. Exact unit C6 metric and shortest walks, the actual two radius-one nets, zero H1 on the two isolated landmarks versus nonzero H1 on the three-landmark triangle boundary.
* `NetCounterexample.lean`: explicitly proves that on an Archimedean ordered field the unit interval admits arbitrarily fine finite meshes; a uniformly continuous path into the two-point realization is constant. Every uniformly continuous map from the three-landmark realization to the two-point realization is constant, and there is no uniform-continuous return homotopy to the identity. This excludes a topological homotopy equivalence in the ordinary real finite-complex setting (compactness and Heine–Cantor identify continuity there with uniform continuity; those general topology theorems are not internalized). Thus same net radius alone is insufficient.
* `WeightStability.lean`: actual shortest positive-weight walks are simple, with at most n−1 edges. The distance perturbation bound and both identity Dowker face inclusions at shift (n−1)η are proved for generic ordered fields. This verifies the standard interleaving estimate underlying OP1.4(i), credited as an application rather than a new theorem. Algebraic stability of persistence diagrams and the sharpness example for the bottleneck metric are not included.

Reproduce in the earlier Dowker Lean module directory (Lean 4.36.0, Std):

```sh
export LEAN_PATH=.
for module in LandmarkRealization LandmarkMetric NetCounterexample WeightStability; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$module.olean" "$module.lean"
done
leanchecker --fresh NetCounterexample
leanchecker --fresh WeightStability
```

All endpoint axiom audits give only standard Lean foundations, with no sorry or new axioms.
