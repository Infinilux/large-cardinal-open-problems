# Kihara–Ng, Problem 5

Source: Kihara and Ng, *The Game-Theoretic Katětov Order and Idealised Effective Subtoposes*,
[arXiv:2602.08138v2, §7.1, Problem 5](https://arxiv.org/html/2602.08138v2#S7.SS1).

The theorem `KiharaNg.problem5` gives the affirmative comparison of the actual
random graph ideal with the actual Solecki ideal in the gamified Katětov order,
and also the strict reverse failure. `KiharaNg.problem5_concrete` has no
hypotheses: it constructs the usual binary Rado graph on the natural numbers
and verifies its defining finite extension property.

The formulation follows Convention 2.5(a),(b′), Convention 2.3, Definitions
3.8–3.9 and Remark 3.10: one fixed stopping antichain gives a single-valued
partial map on infinite strings; each target in the dual ideal has an actual
nonempty branching tree whose every infinite branch halts with output in
the target. The theorem `gameReduce_eval` reads back this partial-function
semantics. The Solecki base consists of actual clopen sets of fair-coin Cantor
measure exactly one half; its ideal consists of families hit by finitely many
points. Its base is proved countably infinite and transferred to the literal
alphabet of natural numbers by an actual bijection.

The two-query forward witness, well-founded tree measure argument for a
single obstructing point, and compilation of arbitrary random-graph queries
to cofinite queries are all proved directly. This addresses the gamified
comparison, not the older ordinary Katětov-order open problem.

## Reproduction

Lean 4.36.0 and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Copy the Lean modules to an empty directory and export its absolute path as
`PROOF`. From a built Mathlib checkout at the pinned revision, run:

```sh
lake env bash -c '
  export LEAN_PATH="$PROOF:$LEAN_PATH"
  for f in KiharaNgGame KiharaNgRandom KiharaNgSolecki KiharaNgPositive \
           KiharaNgStopTree KiharaNgSeparation KiharaNgCompose KiharaNgProblem5 \
           KiharaNgRadoExist
  do
    lean --root="$PROOF" --trust=0 -DwarningAsError=true -o "$PROOF/$f.olean" "$PROOF/$f.lean" || exit
  done
'
```

The final theorems' printed axioms are only the standard Lean foundations
`propext`, `Classical.choice`, and `Quot.sound`.

The affirmative direction also follows from known Katětov comparisons and the source's Fubini collapse (see the existing paper proof and its Hrušák 2017 attribution). The direct two-query proof here is not claimed as a new mathematical insight. The strict reverse separation is the additional candidate contribution.
