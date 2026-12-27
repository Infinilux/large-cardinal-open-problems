# Uniform-support measure choice (Karagila–Yuan Q4.1/Q4.2, Section 3)

Lean companion to
`problems/karagila-yuan-critical-embeddings/paper/UniformSupportConstruction.md`,
Section 3. **This does not formalize the entire symmetric model, its lifting
theorem, or the final Q4.1/Q4.2 result.**

## Kernel-checked results

* The first-`n)-blocks fixers are normal kernels and form a descending
  chain, for any subgroup of the block-permutation product. A subgroup can
  impose the Easton coordinate-support condition independently.
* Using the actual descendant relation on the supplied name arena,
  hereditary support is stable under automorphisms. A rank-bounded
  hereditary bucket is invariant, and its canonical condition/name-pair
  code is invariant. The entire indexed family has this pointwise
  invariance. The code for *one* enumeration has support `H_n`; no common
  support for the sequence of enumeration codes is asserted.
* `UniformSupportChoice.internal_u_choice` constructs actual sets of
  condition/entry pairs for a U-large domain and the partial choice graph.
  The graph is hereditarily supported in this typed code arena. Its
  evaluation has exactly one allowed value for every index in the domain,
  and no entries off the domain. Countable completeness is required only
  for supported named sequences, and the ultrafilter dichotomy only for
  supported named subsets. There is no U-choice hypothesis.
* The value relation chooses the least index in a **ground** well-order
  of one enumeration. The proof handles repetitions without well-ordering
  any of the families in the extension. No ambient choice function is
  selected and then asserted to be internal.

## Precise interfaces still to instantiate

The input name arena must supply the action on names, the descendant
relation, an action-invariant rank cutoff, and pointwise representability
of relevant values by descendants of the HS family name. The
`FormulaInterface` isolates the symmetry and truth lemmas for the hit,
miss, and least-enumeration-index formulas. It supplies **forcing
predicates on conditions**, not a graph name or a choice function.
The code constructs the names by collecting those condition/entry pairs.
The ordinal indices and typed pairs still need to be identified with their
actual canonical forcing-name encodings in the Easton symmetric extension.
The model's U must be shown to implement `InternalU`; no well-founded
ultrapower or elementary embedding is claimed here.

Verification, with the pinned Mathlib cache present:

```bash
export PATH="$PWD/lean-next/toolchain/lean-4.36.0-linux/bin:$PATH"
cd lean-next/mathlib4
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/UniformSupportChoice.lean
```

The main theorem uses exactly `[propext, Classical.choice, Quot.sound]`.

