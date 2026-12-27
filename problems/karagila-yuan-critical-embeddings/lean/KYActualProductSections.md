# Actual chosen-high × external-head product generic

`KYActualHeadSubsets.lean` proves all literal ground subsets of the canonical head code belong to the normal-measure target M.

`KYActualProductSections.lean` proves the exact product genericity used by the already staged actual ordinary symmetric-model embedding:

1. For a member D of M coding a product dense set and a ground head p, `actual_high_section` forms its genuine M-owned tail section by bounded first-order Separation. A row z must lie in both D and j(P), extend p, and have exactly the requested high part. Thus an arbitrary trace witness D may have extra objects outside the locus of conditions without creating spurious hits.
2. `section_exact_pair` uses the literal split order isomorphism to identify the section with the tails paired in D with some stronger ground head. It is dense in the genuine high order whenever D is dense in the actual product.
3. The selected high generic H already exists as a ground object. Meeting every such section shows that the heads paired in D with some member of H are dense. This is a ground subset of P, hence in M by the separate head-subsets theorem. The externally supplied head F meets this subset, so F×H meets D.
4. `actualProduct_ordinary_from_chosen_high` verifies the actual `OrdinaryGeneric (actualProduct ...)` interface, with no altered group action, ground carrier, or encoding. `actual_choose_high_product` chooses one high filter J before the universally quantified F, and supplies ordinary product genericity for every externally supplied ordinary source F.

No head generic is constructed in the ambient all-ZFSet source. The statement is conditional on the head generic input and does not model the external extension that supplies it. It uses no closure/distributivity assumption for a high generic chosen after F; the order of the constructions is essential. Lean 4.36.0 strict `--trust=0 -DwarningAsError=true` passed with standard axioms only.
