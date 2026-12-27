# U-choice in the same ground-admitted W as its measure

`GroundActualChoice.lean` uses the exact `GroundArena` and `WType`
from `KYGroundModel`. It restricts the rank-bounded enumeration bucket
to ground-admitted names, not all ambient HS names. The family name's
actual evaluated membership chain supplies admitted descendants.

* `some_ground_large_hit` applies W's countable completeness to the
  actual, ground-admitted, common-support miss-sequence graph constructed
  in `GroundChoiceSequences`. The measure is one `WType` object, and
  the largeness assertions are membership in its actual valuation.
* `ground_actual_u_choice` returns the domain and choice graph as
  values in that **same** W. Their admission and hereditary symmetry
  are witnessed by the concrete recursive names. The domain is in
  the measure (dichotomy is required only for subsets of the index carrier), and the graph is single-valued exactly on this domain
  and takes only allowed values.

Ground-code closure is intentionally explicit. The hypotheses grant
admission for the particular uniformly defined hit/miss tables, their
single canonical countable sequence, and the least-index graph tables;
they do not grant admission for arbitrary ambient tables or check names.
The forcing-formula truth/symmetry clauses are separate from this
ground-admission step. The final Easton instantiation is not yet claimed.

The two main results passed strict verification against the checked
`KYGroundModel`, `GroundChoiceSequences`, and `ChoicePool` modules.
Both use only standard Lean axioms.

