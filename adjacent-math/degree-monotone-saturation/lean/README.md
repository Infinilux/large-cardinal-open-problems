# Five-vertex degree-monotone saturation

Formalizations from
`adjacent-math/degree-monotone-saturation/paper/ExactFiveSaturation.md`
and `ResidueFour.md`, using Mathlib simple graphs and simple walks.
The degree comparisons use all neighbors of each vertex in the actual
ambient graph. When a missing edge is inserted, degrees are evaluated in
the augmented graph, even if the witnessing path uses only old edges.

* `SaturationFive.n_le_four`: the exact saturation number is
  `n.choose 2` for every `n ≤ 4`; every saturator is complete.
* `SaturationFive.exact_order_five`: the exceptional exact value is
  **9**. The witness is `K5` minus one edge. For the lower bound, all ten
  possible unordered edges are represented once, and the kernel checks
  all 1,024 edge subsets in 32 small batches. The path checker is proved
  equivalent to the existence of an actual five-vertex simple path;
  the proof is not an unchecked computation.
* `SaturationFour.residue_four_upper`: for every `t`, a saturated
  graph on `6*t+4` vertices with exactly `7*t+6` edges is obtained
  from `K4` and t disjoint six-cycles, each having one diameter.
  This is the construction/upper bound, not the structural lower bound
  for arbitrary t.

The disjoint-block argument and the six-vertex insertion table adapt
Shin Young Jae's [MIT-licensed Lean formalization](https://github.com/young3325/Degree-Monotone-Path-Saturation/tree/cdb9af1145a15e4769371fcbdb6fd40ee3658c51)
(`DisjointBlocks.lean`, `FiniteBlocks.lean`; license in
`LICENSE-Shin-Young-Jae`). The full residue-2 theorem from that
repository is not claimed here.

Verification with Lean 4.36.0 and Mathlib v4.36.0 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). From the Mathlib checkout, set `DIR` to the absolute directory containing these two Lean files:

```bash
lake env lean --trust=0 -DwarningAsError=true "$DIR/SaturationFive.lean"
lake env lean --trust=0 -DwarningAsError=true "$DIR/ResidueFourUpper.lean"
```

All three theorem checks report only `[propext, Classical.choice, Quot.sound]`.

