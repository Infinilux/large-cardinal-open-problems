# Universal finite strict magma embedding (Lean 4)

Formalization of [the paper answer to Question 7](../paper/UniversalStrictMagmaEmbedding.md).
`StrictMagmaHost.universal_at_finrank` embeds each finite-dimensional algebra
over any field into the magma algebra `MonoidAlgebra` on an explicit finite
magma depending only on its dimension. The embedding is injective, linear and
multiplicative; no associativity, commutativity, or multiplicative unit is
assumed for the source algebra. `StrictMagmaHost.exact_size` proves the host
magma has exactly n(n³+1)+1 elements. The basis-level result works over a
commutative ring and includes n=0.

Verified using Lean 4.36.0 and Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). From the Mathlib checkout:

```sh
lake exe cache get Mathlib/Algebra/MonoidAlgebra/Module.lean Mathlib/LinearAlgebra/Basis/Basic.lean Mathlib/LinearAlgebra/FiniteDimensional/Defs.lean
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/UniversalStrictMagmaEmbedding.lean
```

The three exported endpoints print only propext, Classical.choice and Quot.sound.
