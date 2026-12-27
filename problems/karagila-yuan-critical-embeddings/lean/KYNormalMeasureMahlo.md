# Normal measure implies Mahlo, and hence supplies the ground stages

This module proves the exact large-cardinal input used in the ground-coordinate analysis of Karagila–Yuan §2: an uncountable κ carrying a κ-complete, nonprincipal, pressing-down-normal ultrafilter on `κ.ord.ToType` is Mahlo in the stationary-inaccessibles sense. Consequently its inaccessible non-Mahlo cardinals are unbounded below κ. No hypothesis of cofinal inaccessibles, inaccessibility of κ, or Mahloness is assumed.

* `club_mem_of_pressingDown`: every Mathlib club belongs to the ultrafilter; otherwise the lower endpoints of club gaps press down to a constant, contradicting cofinality and the tail property.
* `inaccessible_of_complete_nonprincipal`: κ-completeness and tails give regularity, and deciding all coordinates of a supposed injection into a smaller powerset contradicts nonprincipality.
* `eventually_regular_initial_ord`: on almost every α, the initial ordinal of its cofinality is α. If not, normality makes the shorter cofinal length constant. Pressing down every entry of its cofinal maps and using κ-completeness would give one common cofinal pattern at two different indices, impossible.
* `eventually_strongPrelimit_card` and `inaccessibleStages_mem`: strong-limitness holds on a measure-one family of these regular initial ordinals, or a regressive bad-powerset witness could be made constant.
* `stationaryInaccessibleMahlo_of_normal_measure` and `activeStages_unbounded_of_normal_measure`: club membership converts the measure-one inaccessibles to stationarity, and the least-inaccessible lemma in `KYMahloStages` yields the desired ground stage set.

The hypotheses expose the **normal** ultrafilter explicitly; normalization from an arbitrary κ-complete nonprincipal ultrafilter is not proved in this module. Also separate is verifying in an actual transitive ultrapower that the target computes the required Mahloness and stage set, or identifies its initial product with the ground product. This file is a cardinal theorem, not a model-identification assertion.

Verified under Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Put the compiled `KYGroundUltrapowerCoding` and `KYMahloStages` modules (and their imports) on `LEAN_PATH`; verify with `lake env lean --trust=0 -DwarningAsError=true KYNormalMeasureMahlo.lean`. All six audited theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.
