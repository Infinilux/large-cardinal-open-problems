# Nonmetrizable one-point CT₃ space

Source: `../paper/NonmetrizableOnePointCT3.md`, answering the CT₃ existence part of Yang–Wu Problem 9.3 and refuting the proposed implication in Problem 9.4 (PDF v2; HTML 9.52 and 9.53). The same construction serves both. This does not address CT₄ existence.

`NonmetrizableOnePointCT3.lean` builds the topology outright on `Option (ℕ × ι)`. The isolated rows are zero-based: the paper's `n ≤ a` and `a < n ≤ b` become respectively `n < a` and `a ≤ n ∧ n < b`. The hyperspace is the subtype of nonempty closed subsets of that space, with the full actual Vietoris topology. The CT₃ map is continuous into the product of those hyperspaces and covers the ambient space with its two nonempty closed outputs while meeting the indicated avoidance conditions.

* `not_firstCountable` and `not_metrizable`: uncountably many branches forbid first countability at the apex, hence metrizability.
* `not_isolated_iff`: the apex is the only nonisolated point when the branch type is uncountable.
* `isClopen_test`: clopen hyperspace tests, including closed sets through the apex.
* `ct3`: complete continuous separation selector for every branch type. Lean uses an arbitrary surjection from naturals to triples; the apex case excludes a finite cube of tests and does not require a size-ordered enumeration.
* `concrete_counterexample`: jointly verifies Hausdorffness, nonmetrizability, CT₃, and exactly one nonisolated point, for the concrete branch type `Set ℕ`. Its uncountability is proved by diagonalization in this file.

Lean 4.36.0, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/NonmetrizableOnePointCT3.lean
```

All printed axiom audits report only `propext`, `Classical.choice`, and `Quot.sound`.
