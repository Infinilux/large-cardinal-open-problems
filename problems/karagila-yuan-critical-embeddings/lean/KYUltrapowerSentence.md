# Pure normal-ultrapower witness

`KYUltrapowerSentence.lean` defines actual pure set-membership formulas and verifies
their realization over a transitive ZF ground.

- `normalMeasureAt` has both the internal ordinal-indexed completeness
  condition and the regressive-function normality condition. All families,
  complements, fibers and functions quantified over are genuine internal set
  codes. `positiveKernelAt` requires the actual ordinal `κ>ω`.
- `boundedUltrapowerAt` checks the exact pool of internal κ→t graphs for a
  transitive set t containing the rank domain, exact U-equivalence classes,
  the exact edge relation on those quotient objects, a bijective collapse
  onto a transitive set, and the exact restriction of the diagonal obtained
  by looking up literal constant function representatives. It gives no
  arbitrary uninterpreted ultrapower predicate.
- `exists_unique_quotient_class` uses a pure internal Separation instance
  to produce the actual equivalence class of each admitted graph, so the
  universal quotient condition cannot hold by omitting class witnesses.
  `collapse_wellFounded` deduces the actual available relation is
  well-founded from the certified collapse and Foundation.
- `realize_positiveKernelAt` verifies the rank V_{κ+1}, transitive target
  and the critical movement/fixation conditions, plus the preceding
  normal-ultrapower witnesses.

This is a **positive witness kernel**, not a proof of the whole target or
relative consistency. The full-elementarity conjunct is separate and should
be realized with the exact Tarski certificate (or a separately verified
Łoś theorem under internal measure-choice). The bounded witness records the
rank restriction, not an amenable class ultrapower on the entire universe.
Quantifiers over admitted sets are not claims about arbitrary external
subsets/families. A transfer to arbitrary possibly externally ill-founded
models is not justified by these transitive-model semantic lemmas.

Build with the existing project paths plus the directory containing
`KYCriticalSentenceParts.olean`:
`lean --trust=0 -DwarningAsError=true -o local/KYUltrapowerSentence.olean KYUltrapowerSentence.lean`.
