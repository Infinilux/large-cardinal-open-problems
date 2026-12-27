# Uniform bounded-rank pools of actual forcing names

`RankBuckets.lean` makes the rank cutoff of Section 3 concrete in
`KYForcingNames.Name`.

* `nameRank` is the ordinal supremum of successor child ranks. It is
  well defined under bisimulation, decreases on immediate children, and
  is invariant under the condition automorphism group.
* `rank_bucket_small` proves smallness in the raw-name branch-index
  universe. By ordinal induction, each level injects into the powerset of
  condition/earlier-name pairs via its extensional entries.
* `val_family_member_descendant` follows the actual evaluated membership
  chain from the Kuratowski-coded row of a family to one of its members.
  Each step is lifted using the actual forcing evaluation equation.
* `actual_u_choice_of_graph_name` constructs the actual HS choice graph
  from the actual HS family name and the row-membership condition. The
  common rank cutoff is the rank of the family name plus one. Neither
  smallness of the bucket nor a separate bounded-witness/descendant
  representation hypothesis is needed.

The forcing truth/symmetry clauses of `FormulaInterface` and named
countable completeness are still explicit inputs. In particular this
does not independently prove those clauses for the hybrid Easton system
or finish Q4.1/Q4.2.

Check after compiling `ActualNameBridge.olean` and the pinned imports:
`lean --trust=0 -DwarningAsError=true RankBuckets.lean`.
The main theorem uses only `[propext, Classical.choice, Quot.sound]`.

