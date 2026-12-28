# Kihara–Ng Problem 6: zero-density versus harmonic summable ideal

This formalizes the **concrete test case** in Kihara and Ng, *The Game-Theoretic Katětov Order and Idealised Effective Subtoposes*, [arXiv:2602.08138v2, Problem 6, p.49](https://arxiv.org/pdf/2602.08138v2#page=49), not its general research programme. It implements the existing paper proofs in the neighbouring `paper/` directory. The general P-ideal collapse is also verified; the supplementary numerical comparisons of arbitrary summable ideals are not claimed here.

The final theorem `KiharaNg.problem6` gives the strict comparison `GameReduce harmonicIdeal densityIdeal ∧ ¬ GameReduce densityIdeal harmonicIdeal`, using the original harmonic weight (zero at 0, 1/n otherwise). The stronger theorem `KiharaNg.density_not_game_below_summable` works for every finite-valued nonnegative weight function of divergent total mass. The actual ideal of asymptotic-density-zero subsets is identified by `zeroDensity_iff_tendsto`. `pIdeal_collapse` proves that classical and gamified Katětov reducibility coincide when the **left** ideal is a P-ideal. No finite uniform bound on the depth of the stopping tree is assumed.

The fixed antichain/branching tree representation follows Convention 2.5 and Definitions 3.8–3.9 of the source. The two tree-infrastructure modules are reused from the related Problem 5 package, with only the import simplified in the stopping-tree module. The remaining modules are:

- `KiharaNgPIdeal.lean`: recursive positive leaf-label sets on a genuine well-founded stopping tree, general collapse.
- `KiharaNgDensity.lean`: actual asymptotic-density-zero ideal and its P property.
- `KiharaNgMass.lean`: actual infinite nonnegative sums, pushforward identity, and finite positive residue-class blocks.
- `KiharaNgSparse.lean`: pairwise disjoint recursively selected blocks, both zero-density and divergent-mass proofs, ordinary Katětov obstruction.
- `KiharaNgHarmonic.lean`: harmonic convergence estimate giving the forward reduction and full original concrete answer.

Dependencies: Lean 4.36.0, Mathlib pinned in `lakefile.toml`. Use `lake build` or compile in the module order above with `lean --trust=0 -DwarningAsError=true`. The checked endpoints print their kernel axiom dependencies. They use only `propext`, `Classical.choice`, and `Quot.sound`.
