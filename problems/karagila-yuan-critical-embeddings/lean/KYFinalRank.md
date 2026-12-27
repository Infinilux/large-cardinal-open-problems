# §5: actual membership-language no-closure argument

* `KYFinalRankSemantics.lean`: the language has just the binary membership
  relation. In a transitive ZF-set container, coded unordered pairs,
  Kuratowski pairs, and graph evaluation are absolute. The source
  carrier is exactly `{x ∈ W | rank(x) ≤ κ}`, representing the
  V_(κ+1) cut; it is transitive by the rank inequality.
* `KYFinalRankFormulas.lean`: `ChoiceFor` is expressed by checking
  actual graph entries, totality on the family, and uniqueness.
  `allRows` says every listed coordinate has an ω-family with no choice
  graph in the carrier. It is one membership-language formula.
* `KYFinalRankNoClosure.lean`: `not_closed_of_rank_elementary` transfers
  `allRows` and functionality of the row indexing graph to the transitive
  target of an actual elementary map. Once a set-coded sequence graph
  belongs to W and chooses from the family at η, its values belong to
  the target by transitivity. Relative countable closure would place
  that very graph inside the target, contradicting the transferred
  `ChoiceFor` statement. No ambient countable choice supplies the graph.

Inputs not supplied by this module: the genuine W and source coordinate
family A,C; their admission at the rank cut; the §4 W-internal no-choice
proof for each actual local row; the choice of η in e(A); ω fixed by e;
and the §5 ground-admissible, uniformly supported sequence graph whose
evaluation picks from the intended row of e(C). The source row
functionalities and target high-row membership are retained as explicit
set-membership inputs, not presumed target no-choice facts. Nothing here
proves existence of the original forcing generic or the entire Q4.1/Q4.2
construction.

Build in this order after `MembershipTailFormula` and `KYRankGraph`:
`KYFinalRankSemantics`, `KYFinalRankFormulas`, `KYFinalRankNoClosure`.
Use Lean 4.36.0 with `--trust=0 -DwarningAsError=true`.
