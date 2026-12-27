# Prior-owned short sequences in the actual relative ultrapower

The checked target is the genuine transitive collapse of the prior-ground ultrapower, not the ambient all-functions ultrapower.

- `KYPriorSeedGraphRead.lean`: relative Łoś proves that evaluating the lifted literal graph of an admitted function at the actual κ seed gives exactly the collapse value of its reduced-power class.
- `KYPriorRepresentativeFamily.lean`: a prior-owned sequence of elements of one actual target set has an entire **prior-owned graph** of representatives. One transitive prior bound supplies a single literal bounded collapse table. Its exact first-order relation of available representatives is formed inside the prior model, and prior Choice chooses its graph.
- `KYPriorShortSequence.lean`: the literal graph of any such prior-owned sequence on a subset of κ belongs to the lifted target. The domain itself is recovered as j(I)∩κ. The lifted representative family is applied at the fixed i, and the selected lifted function is then evaluated at κ; bounded Separation in the lifted model recovers the exact original graph.
- `KYPriorSequenceCover.lean`: the same closure holds for a target-owned domain with a **prior-owned coded surjection from κ**, using exact prior and lifted graph joins. Every prior ordinal is itself in the target. Thus the native internal κ-cover of an ordinal γ below the prior κ⁺, when supplied, gives exactly the sequence closure needed for a γ-stage limit in a prior-coded tail descent.

No list of ambient functions, ambient uncountable κ, ambient completeness, or ambient cardinal inequality is used. The argument gives the bounded short-sequence bridge for the actual high tail as soon as its condition set is provided as the target bound. It does not yet construct the prior-owned high generic J: the internal dense-family cardinal bound, the native tail lower-bound theorem, and the prior-coded descent still have to be assembled.

All modules passed Lean 4.36.0 with pinned Mathlib, `--trust=0 -DwarningAsError=true`; audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
