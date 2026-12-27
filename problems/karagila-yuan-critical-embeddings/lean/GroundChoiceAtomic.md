# Atomic construction in the exact ground-admitted W

`GroundChoiceAtomic.lean` combines `GroundActualChoice` with the explicit
atomic obligation pool in `ChoicePool`. Its entry point,
`UniformSupportChoice.ActualNameBridge.ground_u_choice_selectedGeneric`,
returns an actual Kuratowski graph and U-large domain in the same
`KYGroundModel.WType` as the measure.

* The enumeration is restricted to **ground-admitted** names of bounded
  rank. This restriction is invariant under the actual group action.
* Hit, miss, and least-index conditions are generated from the checked
  atomic forcing theory. There is no additional opaque formula-interface
  argument.
* Countable completeness is applied only to the exact internally coded
  miss sequence.
* The ground model must recognize the specifically generated hit/miss,
  sequence, and least-index tables as ground codes and admit their declared
  name constructors. The theorem never assumes all ambient tables are
  ground. These are explicit ground-closure hypotheses, not claims that
  formal Easton support and the initial lifting construction are finished.

Strict Lean check passed, using only
`[propext, Classical.choice, Quot.sound]`.

