# Actual name choice to Łoś on the evaluated model

`ActualLosBridge.lean` connects `ChoicePool.lean` directly to
`InternalLos.lean`. A model-admissibility witness must come from an
actual recursive, hereditarily symmetric name and its ZFSet valuation.
The value carrier injects into that valuation universe. Ordinary
formation of nonempty set-valued fibers is kept separate from choice.

* `actual_uChoice_for_los` checks that actual U and the named measure are
  the same U and transports the actual HS domain and exact Kuratowski
  graph from Section 3 to the model's partial-graph requirement.
* `los_from_actual_support` uses that result for full first-order Łoś,
  with ordinary base Separation/Collection. It takes no U-choice
  hypothesis and does not assume arbitrary ambient graphs are admissible.

The actual model must still supply admission of the relevant ground
names, family formation, countable completeness on supported code
sequences, and the explicit generic obligations. This theorem is not
the full Easton construction or Q4.1/Q4.2.

Strict verification: import the compiled `ChoicePool` and `InternalLos`
modules and check with `--trust=0 -DwarningAsError=true`.
Only the standard three Lean axioms are used.

