# Continuous point–closed-set separation (CT₃), Problem 9.2

Source paper proof: `../paper/ZeroDimensionalCT3.md` (Yang–Wu PDF v2 Problem 9.2, HTML v2 Problem 9.51). This is independent of the dense-real counterexample for Problem 9.1.

`ZeroDimensionalCT3.lean` implements the domain of points and nonempty closed sets avoiding those points, using mathlib's genuine powerset Vietoris topology restricted to nonempty closed sets, and constructs a continuous ordered pair of nonempty closed sets covering the space with the required avoidance properties. No regularity axiom or weaker topology is substituted.

* `ct3_of_secondCountable_zeroDimensional`: second-countable zero-dimensional spaces have CT₃. The selector uses the least admissible element of a countable clopen basis.
* `ct3_real_subspace_of_empty_interior`: the stronger real-subspace result, via intervals with endpoints outside the subspace.
* `ct3_rat` and `ct3_irrational`: both halves of Problem 9.2. `ct3_rational_real_subspace` is the equivalent rational real-subspace presentation.

This module resolves the stated rational/irrational problem. It does not imply that every dense subspace of every CT₃ space is CT₃.

Lean 4.36.0, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With this mathlib available on Lean's search path:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/ZeroDimensionalCT3.lean
```

Each audited theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
