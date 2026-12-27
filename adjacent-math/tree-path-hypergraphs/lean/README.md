# Lean check: five-point local-conditions counterexample

Run from the repository root with Lean 4.36.0 (no Mathlib required):

```sh
lean --trust=0 -DwarningAsError=true adjacent-math/tree-path-hypergraphs/lean/LocalConditionsCounterexample.lean
```

The declaration `TreePathHypergraphs.LocalConditions.fivePointCounterexample`
checks the finite Helly property, chordality of the intersection graph, and
all three local interval orderings, and rules out **every** loopless symmetric
acyclic adjacency relation on the five named vertices as a path support.
Any simple tree on those vertices is among the excluded graphs. The proof
converts arbitrary adjacency to its ten edge bits, then uses a finite Boolean
certificate checked by `decide +kernel`. The endpoint's printed axiom list
is `[propext, Quot.sound]`; there is no `sorry`, `native_decide`, or
`Classical.choice`.

Scope: this file formalizes the five-vertex, three-member example, not the
minimality claim, infinite bipartiteness family, or seven-vertex example in
the paper note.

