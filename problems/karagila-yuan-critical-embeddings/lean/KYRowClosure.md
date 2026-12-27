# Rank-bounded genuine global nonclosure

These files distinguish the surrounding class ultrapower from its
set-sized rank restriction. The actual symmetric-source forcing and
orbit construction are unchanged.

- **KYRankBoundedClosure.lean**: if a literal graph (w) chooses
  from an actual family graph (d), then `w.rank ≤ d.rank`.
  A Kuratowski-pair entry ((n,w(n))) has rank no greater than the
  family entry ((n,A_n)), because (w(n)∈A_n).
  If ((η,d)∈e(C)) and `e(C).rank ≤ jκ`, the actual glued graph
  has **rank < jκ**. No uniform bound at a guessed successor cardinal
  is required. `relativeRowClosed_of_rankPart` transports global
  closure to exactly the family-choice closure used by the proof.
- **KYActualRowClosedObstruction.lean**: takes the checked actual
  forcing/name/selector/ground-code construction through its
  native terminal row contradiction. The only proof change in
  existing chain steps is using `RelativeRowClosed` instead of
  literal closure of the entire rank segment. The native theorem
  `actualSource_no_globalClosed_for_W_rankGraph` excludes
  countable closure of the surrounding target when the rank
  restriction is a W-coded critical graph.
- **KYRankImage.lean**: proves that the image of the actual internal
  rank domain is exactly the corresponding rank part of the actual
  target. The proof transports the pure membership rank-domain
  formula by full elementarity, using transitivity and ZF in both
  carriers. Relativization gives the elementary set restriction.
- **KYActualGlobalClosureObstruction.lean**:
  `actualSource_no_globally_closed_genuine_embedding` consumes an
  actual global elementary map, its identified W-coded restriction
  graph, and the actual source forcing inputs. Neither the rank image
  identification nor the elementarity of the restriction is assumed.
- **KYRankClosureDiagnostic.lean**: literal unrestricted closure of
  a transitive rank target already fails via a constant sequence
  with value of maximal source rank. This alone says nothing about
  closure of an actual global ultrapower and is not the §5 obstruction.

The paper’s closure threshold is sequences of all lengths below κ⁺
([Karagila–Yuan, footnote 2 and §4](https://arxiv.org/pdf/2401.02951v2#page=7)).
The present obstruction rules out even relative countable closure of the
actual global target under the specified genuine map and coded restriction.
It does not assume or assert that a generic over an ambient universe exists
inside that universe. The syntactic/arbitrary-model relative-consistency
bridge is still a separate obligation.

All modules have been built with Lean 4.36 `--trust=0 -DwarningAsError=true`;
the principal checks report only `propext, Classical.choice, Quot.sound`.
