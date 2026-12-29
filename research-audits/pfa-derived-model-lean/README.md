# New derived model Θ-bound: Lean proof companion

**Status: partial formalization over explicit interfaces.** The mathematical
statement is: if κ is a limit of Woodin cardinals and the ground satisfies
CP(κ⁺, cf κ), the new derived model has Θ < (κ⁺)ᴠ, with no non-LSA assumption.
The corresponding PFA application is for cf κ = ω. The code does not certify
the complete set-theoretic argument or prove PFA implies CP.

The entry point `PFADerivedModel.Theta.theta_lt_of_covering_interfaces` checks
the proof from the abstract collapse, derived-model, and covering inputs to
the bound. It constructs an invariant set from all codes of the finite-edit
orbit, proves its membership using the given internal table, extracts the
section, and then constructs the stage-image matrix. It handles the initial
and successor Solovay cases and invokes an explicit input for the ADℝ case.

The unverified set-theoretic inputs include: the actual collapse presentation
and forcing semantics, existence of one correct bounded name and a joint
internal enumeration/table, the relevant Solovay case analysis and surjections,
groundness by forcing homogeneity, internal countability and choice, and the
application of ground CP with small entries. See the arguments of
`OrbitInput`, `Surjections`, and `CoveringInterface` for exact boundaries.
None is declared as a Lean axiom, and no LSA or non-LSA assumption is used.

`PFAWadgeGame.lean` separately proves Wadge semilinearity from integer-game
determinacy and checks the equal-rank reduction direction. This is not a
formal derivation of the name/table input for the actual forcing.

## Reproduce with Lean 4.36.0

```sh
build=$(mktemp -d)
lean --trust=0 -DwarningAsError=true -o "$build/PFADerivedModelCore.olean" PFADerivedModelCore.lean
lean --trust=0 -DwarningAsError=true -o "$build/PFAWadgeGame.olean" PFAWadgeGame.lean
LEAN_PATH="$build" lean --trust=0 -DwarningAsError=true PFAThetaBound.lean
```
