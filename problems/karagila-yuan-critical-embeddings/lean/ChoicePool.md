# Explicit atomic pool and generic obligations for Section 3

`ChoicePool.lean` eliminates the arbitrary truth-pool parameters of
`ChoiceFormulas.lean`. It uses the proven descendant-name theory of
`KYDescendantNames.lean`.

The pool consists of the bounded-rank candidate level and the descendants
of the Kuratowski row-pair names made from a ground index and a candidate.
It is proved small, closed under real child names, and contains the
family, all necessary row-pair names and all rank-bounded candidates.

`actual_u_choice_selectedGeneric` requires only one explicit generic
obligation collection: the union of the usual atomic obligations for this
pool and the dense decisions for supported ground condition/index codes.
It constructs actual recursive HS names for a U-large domain and the
choice graph on it. No arbitrary atomic pool, `FormulaInterface`, or
pre-existing internal choice graph is an input.

The premise that the intended Easton generic meets these obligations and
that the named internal measure is countably complete is not proved here.
The theorem uses only standard Lean axioms and passed
`--trust=0 -DwarningAsError=true` against checked
`ChoiceFormulas` and `KYDescendantNames` modules.

