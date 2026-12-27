# Actual graph and translated candidate values (§5)

`KYNestedImageNames` first derives the meaning of an ordinary finite
first-order formula: for parameters b,E,f,η, it asserts that there are
actual graph values U=E(f) and a=U(η) with b∈a. The two graph relations
are Kuratowski graph memberships, not extra first-order primitives.
For each member of a, the two pairs give the explicit membership path
into E. The previously proved small-descendant truth/comprehension
lemma therefore calculates the entire candidate set, without using
a symmetric maximum principle.

`KYConcreteGuardedGraph.concrete_N_not_countablyClosed_from_graph`
takes the actual e graph as the interpretation of an admitted HS name
E. A fixed support subgroup H_m fixes E and the ordinal check name.
For the g-translated candidate, exact name translation replaces f_n by
g·f_n. That translated graph also selects source block members; its
image e(g·f_n) has an actual graph value at η by ordinary elementarity.
Ordinary forcing truth in the same Γ computes the translated candidate
as that unique value. This proves hActive in the preceding concrete
theorem (indeed the equality of each translated candidate with its own
translated image value holds in Γ even before adding the g·p guard).
No proof assumes p remains in a translated generic, and no assertion
about e's interpretation in a different generic is needed. The orbit
union still uses the genuine guards g·p and only active terms contribute.

Remaining inputs are explicit: the original relative-consistency
background (ground arena, ordinary generic and the large-cardinal
lifting data); the exact actual e graph and its support, an admitted
check name for the selected ordinal η, the concrete ground input/pair/
action admissions, and ground admission of the one explicit orbit
sequence name. A pointwise list of admitted names does not by itself
supply the latter; it is a ground Replacement/admission obligation
for the finite definitions, automorphism orbit and ω-indexed table.
The theorem is about the given evaluated W and transitive target, not
a proof that a measurable cardinal supplies the full package.

Build after `KYImageValueNames` and `KYConcreteFinalAssembly`; both
new modules have been checked with Lean 4.36.0 using
`--trust=0 -DwarningAsError=true`.
