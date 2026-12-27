# Four fields: exact win/loss/draw classification

This formalizes the *Four fields* section of [the paper proof](../paper/TwoPlayerEqualTargetAndShortestSubcases.md) in the normalized case (n=2^e). Legal moves are unordered positive-count transfers, and the target stops play.

- `four_win_templates`: the winning set consists of exactly the nonpaired members of the two stated (A_u), (B_u) families.
- `paired_is_losing`: paired positions, including the terminal state, are losing for the first player. After every first-player legal move, the second player can mirror the move on the original untouched pair. Both counts then become even, giving a bounded winning strategy under division by two.
- `four_field_classification`: all remaining positions are draws, with no finite forcing horizon for either side and with a genuinely infinite draw-preserving play.
- `four_draw_safe_reply`: after a player chooses the draw-preserving move, an opponent reply either returns to the draw region or hands the player a winning position. Thus the avoidance strategy also works against an opponent who does not cooperate.
- `FourFieldArithmetic.lean`: implements the odd-count cases by symbolic arithmetic, including the exceptional ((1,3,6,6)) state at target 4. Neither result enumerates a bounded range of target sizes.

No claim is made for the general three-field game.

Lean 4.36.0, no Mathlib:

```sh
lean --trust=0 -DwarningAsError=true -o AtLeastFive.olean AtLeastFive.lean
LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NearUniformShortest.olean NearUniformShortest.lean
LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o PowerOfTwoShortest.olean PowerOfTwoShortest.lean
lean --trust=0 -DwarningAsError=true -o FourFieldArithmetic.olean FourFieldArithmetic.lean
LEAN_PATH=. lean --trust=0 -DwarningAsError=true FourFieldGame.lean
```

All printed axiom lists are subsets of `propext`, `Classical.choice`, `Quot.sound`.
