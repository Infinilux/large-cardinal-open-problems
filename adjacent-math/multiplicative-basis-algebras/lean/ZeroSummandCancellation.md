# Zero-product summand cancellation (Lean 4)

Formalization of [the epsilon=0 case of Question 8](../paper/ZeroSummandCancellation.md).
`ZeroSummandCancellation.algebraZeroSummand_iff` says that direct sum
with an arbitrary zero-product vector-space factor preserves and reflects
existence of a multiplicative basis over an arbitrary field. A
multiplicative basis is an independent spanning set whose pairwise
products are zero or scalar multiples of individual basis elements.
No dimension, associativity, commutativity, or unit assumption is used
on the algebra. This does not assert cancellation for idempotent or
arbitrary direct summands.

The forward proof extends the independent family of basis vectors
whose second coordinate vanishes, selecting new vectors from the
projected spanning set. Any nonzero product's output line belongs
to this distinguished family. The reverse proof adjoins an ordinary
basis of the zero-product factor.

Run in a Mathlib v4.36.0 checkout (fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with Lean 4.36.0:

```sh
lake exe cache get Mathlib/LinearAlgebra/Basis/Prod.lean Mathlib/LinearAlgebra/Basis/VectorSpace.lean
lake env lean --trust=0 -DwarningAsError=true /absolute/path/ZeroSummandCancellation.lean
```

The cancellation, adjunction, and algebra equivalence endpoints use only
propext, Classical.choice, and Quot.sound.
