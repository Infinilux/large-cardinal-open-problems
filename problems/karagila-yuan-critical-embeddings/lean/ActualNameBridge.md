# Actual recursive name for U-choice

`ActualNameBridge.lean` uses `KYForcingNames.Name` and its genuine
forcing valuation into Mathlib's `ZFSet`. It does not identify internal
graphs with all ambient Lean functions.

* `pairSetName` and `kpairName` are actual recursive names for pairs of
  sets and Kuratowski ordered pairs, with proved evaluation and hereditary
  symmetry lemmas.
* A supported typed domain code becomes an actual HS name by inserting
  check names for ground ordinal indices. A **small** supported typed
  graph code becomes an actual HS name by inserting the actual
  Kuratowski pair names. Both membership/evaluation equations are proved.
* `actual_u_choice` explicitly produces two **recursive HS names**:
  one for the U-large domain and one for the partial choice graph.
  In the actual valuations the graph is single-valued, has exactly that
  domain, and chooses only from the given family. Smallness of the output
  graph code is proved from smallness of the chosen enumeration bucket,
  not assumed separately.

The theorem still assumes the rank-bounded pool is small in the raw-name
universe, the family has bounded HS representatives, and the symmetry/
truth clauses for the hit/miss/least-index formulas. It does not establish
these clauses in the Easton model, nor a converse representation of every
HS graph by such a typed graph code. The final Q4.1/Q4.2 theorem is not claimed.

Strict verification: import compiled `KYForcingNames.olean` and
`UniformSupportChoice.olean`, and check using
`lean --trust=0 -DwarningAsError=true ActualNameBridge.lean`.
The main theorem reports only `[propext, Classical.choice, Quot.sound]`.

