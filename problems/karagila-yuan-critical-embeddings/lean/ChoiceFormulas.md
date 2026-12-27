# U-choice from actual atomic forcing

`ChoiceFormulas.lean` connects the actual recursive name proof to
`KYAtomicForcing.lean`. The main entry point is
`UniformSupportChoice.ActualNameBridge.actual_u_choice_atomic`.

1. Membership in a family row is expressed by two **actual atomic
   membership force predicates**: the ordered pair of the ground index
   and a descendant name for the row is in the family, and the candidate
   name is in that row. Atomic truth plus functionality of the evaluated
   family graph proves the exact valuation property.
2. Construct the hit predicate by existential search over the ground
   bucket of supported names. Construct its miss predicate by the
   explicit incompatibility name. For a fixed enumeration index,
   exclude all earlier hits using another incompatibility code, and
   intersect with the named membership evidence via common refinements.
3. Thus the symmetry and truth of all three formulas are derived:
   **the main theorem takes no `FormulaInterface` hypothesis**.
   It outputs actual recursively defined HS names with Kuratowski graph
   valuations, rather than merely an external function or an abstract
   typed code.

The hypotheses still describe the actual construction boundary:
a valid HS family graph, a directed/upward generic meeting the
specified named decision and atomic obligations, an atomic truth pool
containing the relevant names, and the internal countably complete U
on supported codes. This does not prove that the full hybrid Easton
construction supplies every premise of Q4.1/Q4.2.

Compile with `--trust=0 -DwarningAsError=true` after putting compiled
`RankBuckets`, `RealizationOperations`, and `KYAtomicForcing` modules on
the Lean path. The entry points report only
`[propext, Classical.choice, Quot.sound]`.

