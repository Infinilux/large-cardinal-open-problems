# Uniform-support choice to internal Łoś

`SupportLosBridge.lean` imports `UniformSupportChoice.lean` (Section 3)
and `InternalLos.lean` (first-order Łoś for W-admissible graphs).
It defines set and graph admissibility **by supported-name realization**.
The constructed domain and graph require no transfer postulate: their name
codes are themselves the witnesses of admissibility.

* `UniformSupportChoice.LosBridge.realized_uChoice` discharges the
  `UChoice` premise of `InternalLos`. Its internal-ultrafilter laws and the
  measure-choice proof refer to the **same U**: `measureOf_internal` derives
  the named dichotomy from U's complement law, and adds only completeness
  for named countable sequences.
* `UniformSupportChoice.LosBridge.los_from_uniform_support` proves full
  first-order Łoś on the quotient of admissible functions, with **no**
  U-choice argument. Every existential witness is traced to the constructed
  partial graph and the internal union-with-filler totalization.

The hypotheses still require the actual name arena to satisfy the ordinary
set/graph code operations in `RealizationClosure`, the bounded-rank witness
and forcing truth/symmetry clauses in `FamilyFormulaInputs`, named countable
completeness, and base-model Separation/Collection. The code does not
instantiate these from the measurable-cardinal Easton symmetric extension.
This is an interface-level connection, not a formalized consistency result.

Strict checking: add the directory containing compiled
`UniformSupportChoice.olean` and `InternalLos.olean` to Lean's import path
and run:

```bash
lean --trust=0 -DwarningAsError=true SupportLosBridge.lean
```

Both entry points report only `[propext, Classical.choice, Quot.sound]`.

