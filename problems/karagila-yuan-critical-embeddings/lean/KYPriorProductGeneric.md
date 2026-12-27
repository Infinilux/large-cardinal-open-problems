# Proper prior-ground product genericity

`KYPriorCollapseInPrior.lean` proves that every value of the actual relative normal-measure ultrapower collapse belongs to the original transitive ground. The proof puts a representative into an actual transitive bound in that ground, uses the prior-owned raw representative pool and its prior-owned rank/recursion table, and compares that table with the external collapse on all predecessors. Multiple names for a reduced class are allowed. The theorem supplies actual inclusion of the full lifted ground in the prior one, not merely inverse traces under the ground embedding.

`KYPriorProductGeneric.lean` proves `actual_prior_product_externalF`. Given the literal order isomorphism from head × tail to the full forcing, recombination by literal union, head fixedness, and the exact low/high stage separation, a supplied native head generic F and lifted tail generic J combine to the native target ordinary generic.

The section at one head condition is formed by lifted-ground Separation over the actual tail condition set; no admission of the set of all head conditions to the lifted model is assumed for that step. The projection across J is formed by prior-ground Separation from the actual prior-owned J code and actual lifted dense-set code. The collapse lemma proves those lifted dense-set codes, and the tail carrier used to trim the J trace, belong to the prior ground. The result is the exact image of F × J under the split, and `prior_product_ordinary` exposes the canonical Presentation interface.

Neither module assumes all ambient subsets belong to either ground. They consume supplied F and J and the literal split, not an existence theorem for either filter or that split. No ambient uncountability or cardinal arithmetic is used. Any internal cardinal arithmetic needed to choose J remains a separate construction.

Both files were checked with Lean 4.36.0, pinned Mathlib, `--trust=0 -DwarningAsError=true`. All audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
