# Rank codes in the actual transitive ZF ground

`KYGroundRank.lean` discharges the ground-rank premise in
`KYOrdinalAdmission.lean`. For every `a ∈ C.ground`, its actual ambient
von Neumann rank code `a.rank.toZFSet` belongs to the ground. The input
is `GroundModelZF C`, first-order ZF satisfaction on the actual
transitive carrier; no external closure under arbitrary functions,
sequences, subsets, or ordinal rank is assumed.

* The pure membership formula `leastTransAt` expresses the least ground
  transitive domain containing its input. Its existence is constructed
  by ambient well-founded induction, using internal Replacement of this
  particular formula to collect the child domains, then Pairing and Union.
* The pure membership formula `graphAt` checks totality and exact pair
  shape on its declared domain and expresses each output by the union
  of its predecessors' successor values. The formula contains no
  ambient rank symbol. For a ground transitive domain, actual ambient
  Foundation proves that the formula is equivalent to being the actual
  rank graph, so single-valuedness follows.
* A second well-founded induction constructs the graph using two fixed
  internal Replacement formulas, `graphOut` and `succRankOut`, to collect
  the child graphs and the child successor ordinals. Union of the latter
  gives the actual rank code of the root. The graph is the union of
  child graphs with one additional root pair.

Main theorems are `rankGround_of_groundZF`,
`ordinal_in_ground_of_groundZF`, and
`admit_check_of_W_ordinal_of_groundZF`. The check-name theorem still
requires ground check-name admission itself. No existence of the
transitive ground or relative-consistency implication is inferred here.

