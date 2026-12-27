# Karagila–Yuan: uniform-support gluing at a high coordinate

Partial formalization of section 5 of
[the repository's proof](../paper/UniformSupportConstruction.md).
The Lean files formalize restriction of a name to a forcing condition,
its evaluation against an upward closed directed generic filter, covariance
under forcing automorphisms, and the union over the chosen support subgroup.
All rows of the resulting sequence have one and the same support, and
hereditarily symmetric immediate constituents stay hereditarily symmetric.

The high-coordinate theorem transports tail equality through an embedding
that fixes all bounds below the critical point. The bound is permitted to
depend on the automorphism. The final obstruction uses countable closure
only for sequences admitted by the source model.

The subname type, its evaluation, the elementary transfer of a
bounded-formula tail equality, and identification of translated name
values under their corresponding conditions are explicit interfaces.
Neither construction of the full symmetric extension and the lifted
embedding nor Q4.1/Q4.2 as relative consistency statements is established
by these files.

Run on Lean 4.36.0 with Mathlib v4.36.0, with this directory on
`LEAN_PATH` after compiling `UniformNameGluing.lean` to an olean.
Both files pass `lean --trust=0 -DwarningAsError=true`; entry points use
only the standard Lean axioms or no axioms.
