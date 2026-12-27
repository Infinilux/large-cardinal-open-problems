# Actual Section 4 no-choice in the admitted symmetric model

`KYCohenNoChoice.lean` completes the forcing-to-model bridge for the canonical Cohen family. Its primary theorem, `KYCohenNames.ChoiceTruth.actual_noChoice_truthOnly`, rules out any actual W-admitted `KYRankGraph.ChoiceFor` graph for `Name.val F (familyName ...)`.

The theorem uses only the ordinary first-order obligations for the admitted HS pool. An assumed choice graph satisfies the displayed pure-membership single-valued formula, so the general truth theorem produces a condition forcing it. For every ground index n, the actual graph and block valuation equations select a literal row i in the chosen graph value. Atomic truth decides that exact Kuratowski pair on the given generic; directedness gives a decision below the single-valuedness condition. `force_single_graph` checks that literal pair and graph-value formulas force the previously isolated local functionality law. The syntactic fresh-transposition contradiction then applies, with no generic-through-arbitrary-condition assumption and no extra row-decision or local functionality premise.

The file also gives an independent constructive proof of dense row decisions and an alternative no-choice argument using a named dense obstruction. That alternative meets the obstruction in the **same** generic and uses actual single-valuedness there.

Remaining premises specify the actual ground name arena and admission of the canonical family and literal pair constructors, the concrete row action on ground-admitted names, and genericity for the pool's first-order obligations. They do not assert the no-choice property. The result does not by itself construct the end-to-end symmetric extension from one measurable.

Strictly check with Lean 4.36.0 and pinned Mathlib with `KYCohenNames.olean`, `KYForcingConnectives.olean`, `KYGroundTruth.olean`, `KYRankGraph.olean` and their dependencies on `LEAN_PATH`: `lean -j1 --trust=0 -DwarningAsError=true lean-next/ky-symmetrization/KYCohenNoChoice.lean`.
