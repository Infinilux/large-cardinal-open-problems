# Actual global Cohen-family and choice graphs (§§4–5)

`KYCanonicalGraphs` starts with the actual local names from
`KYCohenNames`. It constructs the nested family on the set of ground
coordinate ordinals, and for every n a graph selecting the indicated
row (in the paper, row 0) from block n at each coordinate. These names
are hereditarily symmetric, have their exact evaluated Kuratowski
graphs, and the latter concretely satisfy the source selection formula
used in `KYFinalRankSelector`. The local finite ordinal name
`KYCohenNames.natCode` is proved equal to the natural coding used in
the final ω graph.

The stage labels and local row columns are bounded below κ; the local
family has rank strictly below κ, whereas the global family and the
coordinate choice graphs are proved to have rank at most κ. Translates
are actual reindexings by the block permutation. For a permitted
Easton-supported automorphism, boundedness at κ supplies a strict cut
above its support, and evaluation yields actual agreement of the
original and translated Kuratowski graph values at every coordinate on
that tail.

`KYCanonicalRankInputs` packages these into membership in the
evaluated W rank cut, taking only ground admission of the actual
coordinate, family, selection, and translated selection names. It also
assembles the old-row no-choice condition from the as-yet-separate local
semantic no-choice argument, and verifies functionality of all graphs.

This does not assume that any global choice graph over blocks belongs
to W. Nor does it assert ground admission of arbitrary Lean functions,
the formal forcing truth bridge for the active descendant names, or
the existence of the original generic.

Build after `KYCohenNames` and `KYFinalRankSelector`; use
Lean 4.36.0, `--trust=0 -DwarningAsError=true`.
