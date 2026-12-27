# Doubling rule: the equal-target two-player game, at least five fields

This module formalizes the full *At least five fields* section of [the paper proof](../paper/TwoPlayerEqualTargetAndShortestSubcases.md). It does not assert the four-field classification, the shortest-move results, or a solution to the open general three-field game.

`Move` uses lists up to permutation (unordered fields), transfers from a strictly larger positive count to a smaller one, and never creates an empty field. `Valid` enforces positivity, the field count, and the total (kn). The result holds for all positive integral targets (n), with no external fairability assumption.

- `DoublingRule.direct_iff`: exactly one winning unordered state if (n) is even, ((n/2,3n/2,n,\ldots,n)), and none if (n) is odd.
- `DoublingRule.classification`: the target is terminal; a direct predecessor wins in one move; all other legal states are draws. From any such draw neither side forces a win in any fixed horizon, and there is an actual infinite draw-preserving play.
- `DoublingRule.strategy_certificate` and `draw_safe_if_opponent_first`: either player can avoid loss starting from a draw, without assuming any bound on the length of play. At one's own turn, choose the target if available, or a draw-preserving move; after any opponent reply the game is still safe and nonterminal.

Checks, Lean 4.36.0, no Mathlib:

```sh
lean --trust=0 -DwarningAsError=true AtLeastFive.lean
```

Printed axioms are limited to `propext`, `Quot.sound`, and, for the classical strategy and the infinite play, `Classical.choice`.
