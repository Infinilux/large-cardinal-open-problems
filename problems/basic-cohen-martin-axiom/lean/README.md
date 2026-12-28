# Basic Cohen model: external finite-support argument

This is the external part of the affirmative answer that MA(ℵ₀) fails in the Basic Cohen model, asked by Tachtsis, *On Free Ultrafilters on ω with Well-Orderable Bases in ZF*, JSL, [DOI 10.1017/jsl.2024.71](https://doi.org/10.1017/jsl.2024.71), Remark 5.27(3), printed p. 1592. It also supplies the hypothesis for the stronger complete-Boolean-algebra version, connected to the earlier MLQ [DOI 10.1002/malq.202000031](https://doi.org/10.1002/malq.202000031), Problem 3.17(3). See the [paper proof](../paper/BasicCohenMartinAxiom.md) and [native ZF part](../lean-yesmetazfc/README.md).

* `CohenSupport.lean`: actual finite partial binary-matrix conditions and coordinate permutations; the ground-definable prefix and distinctness tests are dense; the row-prefix and finite-support argument prohibits a dense split.
* `CohenModelBridge.lean`: actual directed, weaker-closed generic filter is exactly the finite conditions fitting its union matrix (`fits_iff_member`); finite-supported membership truth in that filter gives the required symmetry interface. `basicCohen_rows` proves every finite cylinder contains arbitrarily many Cohen rows and no allowed subset splits every cylinder.

**Scope.** The standard Basic Cohen symmetric-model construction (Jech, *The Axiom of Choice*, 1973, §5.3), that the unordered set of coordinate reals belongs to it, and the ordinary forcing truth and symmetry theorems supply the interfaces `MatrixFilter`, `GroundTests`, and `ActualNameView` with the finite-coordinate-supported name for each model subset. Those standard forcing metatheorems are cited external inputs, not claimed to be rebuilt in Lean here. In particular, `GroundTests` only requires meeting the specific dense sets defined by finite ground-model parameters; it does not assume an impossible generic over all extension subsets. The new finite-support argument and the filter-membership step are proved, not assumed. The external conclusion has the literal hypotheses used by the native ZF bridge under the usual identification of internal reals and finite cylinders in the transitive symmetric model. No internal enumeration of the set of Cohen reals is used.

Run with Lean 4.36.0:
```sh
lake update
lake build
lake env lean --trust=0 -DwarningAsError=true CohenSupport.lean
lake env lean --trust=0 -DwarningAsError=true CohenModelBridge.lean
```
The endpoint axiom audits are printed in the source. This package does not purport to prove the full symmetric-model existence theorem formally or to settle the unrelated implication ACω ⇒ MA(ℵ₀).
