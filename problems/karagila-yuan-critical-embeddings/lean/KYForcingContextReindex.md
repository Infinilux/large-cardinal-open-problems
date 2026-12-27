# Exact target recoding preserves the forcing parameters

`KYForcingContextReindex.lean` changes the *typed condition carrier*
along an exact order isomorphism while retaining the original literal
ground condition set, order graph, support tables, action graph, and
finite tags. The new encoding is the old encoding composed with the
order isomorphism. All eleven compiler parameters are proved unchanged.
One can use a separately checked equivariant action, or use the pulled-back
actual action for which equivariance is immediate and formally proved.

Thus a target presentation on the literal conditions of the collapsed
ground ultrapower can be used unchanged on its factored condition
carrier. The same ground elementary map supplies the same parameter
transport proof. It does not require a second exact-code transport
assumption for the factored presentation.

For the concrete Easton factor, exact recombination codes the pair
(head p, tail t) by the literal union of `conditionCode p` and the tail
bit graph. Consequently its empty-tail code reduces to `conditionCode p`.
Use `reindexTarget_factorCode_of_fixed` with that equality and literal
ground fixation of the head code, then `productLiftData` derives
`mapsForcing`. The target presentation must still have its actual
ordinary order, group/indices and action table codes; this module does
not construct those tables or prove the geometric factorization.

