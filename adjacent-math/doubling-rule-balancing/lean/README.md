# Verified Lean modules for the doubling rule

These modules formalize the four-field and at-least-five-field equal-target game classifications and both exact shortest-move families from [the paper proof](../paper/TwoPlayerEqualTargetAndShortestSubcases.md).

| File | Main theorems and scope |
| --- | --- |
| [AtLeastFive.lean](AtLeastFive.lean) | `classification`, `direct_iff`, `strategy_certificate`: for (k\ge5), only the target is terminal; exactly one unordered predecessor wins in one move when the target is even; other states are draws. This holds for every positive integral target, without a fairability hypothesis. |
| [FourFieldArithmetic.lean](FourFieldArithmetic.lean), [FourFieldGame.lean](FourFieldGame.lean) | `four_field_classification`, `four_win_templates`, `four_draw_safe_reply`: for normalized target (2^e), paired states are losing, their nonpaired predecessors are winning, and the rest are draws. Includes both exact predecessor templates and the parity case analysis. |
| [FourFieldScaling.lean](FourFieldScaling.lean) | `four_field_fairable_classification` extends the four-field result to every fairable equal-target state. `four_field_fairable_factor` proves directly that a fairable target equals the initial gcd times a power of two: each move preserves or doubles the gcd. Rescaling preserves legal moves and the win/draw outcomes. |
| [NearUniformShortest.lean](NearUniformShortest.lean) | `near_uniform_upper`, `near_uniform_sharp`: exact worst minimum `max(N-k-1,0)` for (k\le N<2k), with a matching explicit initial state. |
| [PowerOfTwoShortest.lean](PowerOfTwoShortest.lean) | `power_two_good_pair_exact`: for good equal-target pairs with (n=2^e), exact worst minimum ((k-1)e). Also `power_two_upper` for any single state whose common odd divisors are trivial. |

The moves act on lists up to permutation and never create an empty field. The equal target is terminal. A draw result includes an actual infinite draw-preserving play and a safe-response strategy against arbitrary legal opposition. The modules do not claim a solution to the general three-field game or to the general shortest-move problem outside the two stated families.

## Reproduce

Lean 4.36.0, no Mathlib. From this folder:

```sh
export LEAN_PATH=.
for module in AtLeastFive NearUniformShortest PowerOfTwoShortest FourFieldArithmetic FourFieldGame FourFieldScaling; do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit 1
done
```

The source files print the theorem axioms. Every list is a subset of `propext`, `Classical.choice`, `Quot.sound`; no module uses `sorry`, external computation or added axioms.
