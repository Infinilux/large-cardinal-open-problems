# Ground-bounded Power Set and Infinity names

`KYPowerSets.lean` constructs the internal Power Set name without assuming that the evaluated symmetric model has power sets.

1. A normalized subset name contains only refinements of original root entries. Decoder injectivity is proved by foundation on the actual Kuratowski set codes. Thus every ground code for a normalized candidate lies in one bound: the ground condition-code set times the double union of the parent code.
2. Start with the **ground** power set of this bound, whose elements are precisely the subsets in the ground class, not all ambient subsets. A bounded ground separation selects codes for normalized hereditary-symmetry candidates. A top-labelled product with this code collection is decoded as an actual name.
3. The name inherits the support of the parent, and its members evaluate to internal subsets by upward closure of the generic filter. Every internal subset occurs, using the checked Separation name for membership and its exact inherited root-entry bound.

`power_in_W_of_separation` verifies the pure-membership Power Set axiom with the displayed ground-code operations, support/filter assumptions and admitted-pool genericity. These ground inputs are not an assertion of Power Set in W. `Pure.infinity_in_W` separately verifies the Infinity axiom from admission of the actual check name of omega; no admission of every ambient check name is used.

Use Lean 4.36.0 and pinned Mathlib, with `KYSeparation.olean` and its `KYGroundTruth`, `KYFirstOrderForcing`, `KYAtomicForcing`, `KYGroundModel`, `ActualNameBridge`, `UniformSupportChoice`, `KYForcingNames`, and `InternalLos` dependencies on `LEAN_PATH`. Check with `lean -j1 --trust=0 -DwarningAsError=true lean-next/ky-symmetrization/KYPowerSets.lean`.
