# Ordinary interpretation closure for supported typed name codes

`RealizationOperations.lean` constructs the ordinary set and graph
operations required by `SupportLosBridge`, rather than taking them as
separate closure postulates:

* Intersections use actual common refinements of conditions.
* The complement code contains a condition exactly when it is incompatible
  with every positive condition for that ground index. The corresponding
  deciding subset of the forcing is proved dense.
* Graph unions use union of condition/entry pairs. A constant graph uses
  one HS representative of the fixed value; no family of representatives
  or arbitrary ambient graph is admitted.

`closure_of_generic` assumes an order-preserving action, a directed
upward-closed generic which meets the named ground decisions, the
descending support chain, and pointwise HS representability of the value
carrier. Its conclusion instantiates `RealizationClosure` of the Łoś
bridge. This is at the typed condition/entry-pair layer; the Easton
interpretation and translations to the full recursive name universe are
separate. Strict Lean compilation passed; the closure theorem depends
only on `[propext, Quot.sound]`.

