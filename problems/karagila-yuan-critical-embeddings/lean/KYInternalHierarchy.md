# Internal rank domains in the actual transitive symmetric model

`KYInternalHierarchy.lean` removes the explicit `dom` and `rankSpec`
existence assumptions from the setup of `KYCodedPositiveZF`. If W is
the actual transitive evaluated model, W satisfies the internal pure ZF
axioms and schemas, and the ordinal κ is admitted to W, then W has an
actual set d with
`x ∈ d ↔ x ∈ W ∧ rank(x) < succ κ`. The comparison uses the true ambient
ZFSet rank, and the domain is transitive.

The construction works through an arbitrary admitted actual ordinal,
not only at a cardinal. The pure hierarchy graph formula says each stage
is the union of the model's power sets of all lower stages. Exact
semantics follows by ambient well-founded induction and the rank bound:
for objects in W, being a subset of the stage at β is equivalent to
having ambient rank at most β. The ordinal witness for an object of rank
below α is admitted by transitivity as an element of α.

A separate existence induction uses two fixed internal Replacement
formulas to collect lower hierarchy graphs and the internal power sets
of lower stages. Pairing and Union then assemble the actual next graph
and stage. No claim is made that W contains the ambient power set or an
arbitrary external sequence, and no relative consistency or forcing
existence assertion is needed.

Public entry points: `exists_hierarchy_graph`,
`exists_succ_rank_domain`, and `rank_domain_of_modelOfZF`.

