# Inaccessible, non-Mahlo Easton coordinates

This module formalizes the stage-selection step used in §2 of `UniformSupportConstruction.md`. It proves the least-inaccessible argument using actual mathlib ordinal, cardinal, and club-stationarity definitions, rather than assuming that non-Mahlo stages are cofinal.

* `inaccessibleStages` uses the actual initial ordinals of strongly inaccessible cardinals, not arbitrary ordinals of inaccessible cardinality.
* `StationaryInaccessibleMahlo` defines the convention used here: strongly inaccessible, with stationary strongly inaccessible cardinals below it.
* `activeStages_unbounded_of_inaccessible_unbounded` proves that, if inaccessible cardinals are cofinal below κ, then inaccessible **non-Mahlo** cardinals are also cofinal below κ. For each ground bound, the least inaccessible above that bound cannot see cofinally many inaccessibles below itself.
* `activeStages_unbounded_of_mahlo` derives the cofinality premise from Mahlo proper; `absent_ordinal_stage_of_mahlo` proves the exact no-coordinate-at-κ condition for the Easton factorization if κ is Mahlo in the evaluating universe.

This is an ordinary cardinal/ordinal theorem; it does not itself identify the stage set of an actual classical ultrapower or transfer Mahloness into its target. The normal-measure implication, when available, is a separate module.

Strict verification used Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and `lake env lean --trust=0 -DwarningAsError=true KYMahloStages.lean`. The audits report only `propext`, `Classical.choice` and `Quot.sound`.
