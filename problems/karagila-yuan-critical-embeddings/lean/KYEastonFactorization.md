# Easton product factorization at a missing stage

This module proves an actual order isomorphism for the dependent condition type in `KYEastonCohen.lean`. At a stage η with no active coordinate equal to η, the initial coordinates satisfy `stage a < η` and the tail coordinates satisfy `η < stage a`. Local keys, bounds and extension are those of the existing Easton–Cohen forcing; no alternative abstract condition type is substituted.

* `splitOrderIso` proves that restriction and recombination are mutually inverse and respect the forcing order. The initial factor uses cutoffs δ ≤ η, **including η**. The tail factor uses η < δ. The proof below/boundary cutoffs excludes tail coordinates; above the boundary it takes the maximum of η and the supplied tail bound. `activeSupport_recombine` gives the exact union formula for the two supports.
* `tailCutoffOrderIso` restores all low cutoff tests to the tail without changing any local condition. Those tests are vacuous when the cutoffs are positive.
* `prefix_support_bounded_at_regular_cardinal` proves a **strict uniform bound below κ**, rather than just inclusion in the initial segment, for a regular κ up to the full cutoff bound. `prefixCutoffs_regular_eq` and `tailCutoffs_regular_iff` identify the initial and tail regular cutoff families exactly.
* `prefixOrderEmbedding` identifies inclusion of initial conditions with pairing with the empty tail; the theorem `embedPrefix_tail_empty` verifies every tail bit is unassigned.
* `generic_for_split_regular_tail` connects the particular tail produced by the regular-cutoff split to the earlier actual closure and ordinal generic construction, for a supplied dense enumeration of length at most κ⁺.

This set-sized proof does not establish that the ultrapower has the asserted active stages or that its prefix is literally the ground forcing, nor that the actual ultrapower map acts by this order embedding. Those identification, elementarity and model-transfer facts are separate.

Verification used Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With `KYLocalCohen`, `KYEastonCohen`, `UniformSupportTail`, and `KYEastonTailClosure` compiled and on `LEAN_PATH`:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/KYEastonFactorization.lean
```

The audited theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
