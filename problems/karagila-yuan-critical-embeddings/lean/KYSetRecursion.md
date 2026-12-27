# Actual set-coded well-founded recursion and Mostowski collapse

`KYSetRecursion.lean` takes a transitive carrier that satisfies first-order
ZF, a domain `Q` and Kuratowski edge code `S` in the carrier, and an
external well-foundedness proof of the actual relation on the members of
`Q`. It constructs the real recursion graph as a set of that carrier.
This is not a closure assertion about arbitrary externally given functions.

The actual ambient value uses a well-founded fix on the small subtype of
members of `Q`. The pure membership certificate describes a local graph
on the least internal predecessor-closed domain containing its root. Its
recurrence is equivalent to that actual value by well-founded induction.
For each root the predecessor set is obtained by internal Separation.
Fixed internal Replacement instances collect the predecessor domains,
graphs, and values; Pairing and Union assemble the enlarged local graph.
Another application of the same graph formula over all of `Q`, followed
by Union, obtains the complete recursion graph. A repeated value
Replacement produces its transitive range. Extensionality is required
only for the additional theorem that produces the actual collapse
isomorphism.

The principal results are `exists_ground_graph`,
`exists_ground_mostowski`, and `boundedUltrapower_setRecursion`.
The last has exactly the `KYBoundedUltrapower.SetRecursion` interface and
does not assume extensionality. It discharges that premise of the coded
diagonal restriction when pure ZF on the actual transitive W is available.
It does not construct the forcing extension, prove its ZF axioms, or
supply ambient well-foundedness of the full ultrapower.

