# Łoś over the exact ground-admitted WType

`GroundLosChoice.lean` applies the checked ground-domain U-choice in
`GroundChoiceAtomic` to the internal ultrapower. The carrier is literally
`KYGroundModel.WType`. Set and graph admissibility are both witnessed
by objects in that same W. No arbitrary ambient graph is admitted.

* `uChoice_groundData` uses a specified ground-admitted W measure, its
  actual W-category countable completeness, explicit entry-table
  admission, and ordinary formation of each nonempty family of fibers.
  The computed domain and single-valued graph are W objects.
* `los_groundData` plugs this derived U-choice into full first-order
  Łoś, with ordinary graph/set operations and base Separation/Collection
  separate. `sameU` explicitly transfers largeness of a W object in the
  designated measure to the ultrapower's internal ultrafilter predicate.

This does not supply the remaining Easton ground-code closure or the
global model assumptions of Q4.1/Q4.2. It is the exact evaluated-W
interface, not a blanket interpretation of all ambient HS names.
Strict compilation passed; only the standard three Lean axioms are used.

