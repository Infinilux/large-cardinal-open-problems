# Concrete Cohen row names, block families and the no-choice step

`KYCohenNames.lean` instantiates Section 4 with the actual Easton conditions, uniform block subgroup, extensional names and atomic forcing.

- Block-preserving reindexings act on the actual Easton product; the locally cardinal-small, Easton-supported reindexings form the allowed subgroup, and the one-coordinate swaps are in it.
- A row name contains the check code of exactly the columns assigned one by an active condition. The ordinal code uses von Neumann ordinals. Evaluation, equivariance under row swaps, and the dense condition distinguishing any prescribed two distinct rows are all proved.
- Actual names for the block set and its countable graph are hereditarily symmetric. The countable name is invariant under the full row group. A ground-admission hypothesis for that exact family name puts its evaluated graph in W.
- Assigned opposite bits syntactically refute forced equality of the two actual row names. This is proved from the atomic forcing clauses and equality soundness for check names; no existence of a generic through the condition is assumed.
- `no_supported_row_choice` derives the transposition contradiction for the exact forced graph-value predicate. Its remaining inputs are the ordinary forced single-valued law below the nominated condition and availability of concrete row-value decisions there. It does not assume swap equivariance or incompatibility of different graph values as an unproved interface; the former is transferred by atomic symmetry and the latter follows from the opposite-bit calculation.

Strict check with Lean 4.36.0, pinned Mathlib and the `KYEastonTailClosure`, `KYGroundModel`, `ActualNameBridge` and `KYAtomicForcing` dependency objects on `LEAN_PATH`: `lean -j1 --trust=0 -DwarningAsError=true lean-next/ky-symmetrization/KYCohenNames.lean`.
