# When the two deterministic bandwidth bounds match

Lean 4.36.0 formalization of [MatchingBoundsClassification.md](../paper/MatchingBoundsClassification.md). All counting uses the actual finite directed graph and exact reachability layers. The finite-language family uses an explicit labeled partial DFA and a genuine circular layout.

- `MatchingBounds.lean`: defines the root-depth bound (U), the maximum distinct successor count (d), and (B), the attained maximum of the ceiling of ((|B_l(p)|-1)/l) for actual directed balls. Proves (B\le\max(d,\lceil(U+1)/2\rceil)) and the full criterion `matching_iff`: (U=B) iff (U=d). No assumptions that the reachability layers are disjoint are used.
- `MatchingFamily.lean`: the explicit depth graph yields (U=B=d=q) for every (q>0), (m\ge0).
- `LanguageBandwidth.lean`: actual language semantics (L_m=\{a a 0^m : a\in\mathrm{Fin}(q)\}), pairwise distinct languages as (m) varies, and distinct residual languages for all states of the explicit DFA. The general finite-alphabet matching bound is at most (q).
- `ExactLanguageLayout.lean`: a concrete circular partial DFA of width (q) recognizing (L_m); conversely, **every** circular partial DFA recognizing (L_m) has width at least (q), not just layouts of the explicit DFA.
- `TrimBridge.lean`: derives the bounded-depth assumptions from ordinary trim partial-DFA semantics and an attained positive maximum accepted-word length. Exposes the general classification directly for a finite-language DFA.

This is the matching-bounds result, not the separate fixed-bandwidth decision algorithm. The general source inequalities relating (B,U) to the optimal width of arbitrary languages are not re-proved here; the optimal width of the constructed family is checked directly in both directions.

## Check

Lean 4.36.0, no Mathlib, from this directory:

```sh
export LEAN_PATH=.
for m in MatchingBounds MatchingFamily LanguageBandwidth ExactLanguageLayout TrimBridge; do
  lean --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
```

Only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` appear in the printed theorem reports.
