# Lean status

- `FixedCutoff.lean`: abstract final contradiction from explicit order, orbit, and application-transport hypotheses. No `sorry` or new axioms are written.
- This is not a full formalization of Dimonte's Icarus inner models, nor is the second inequality proved.
- Toolchain pinned to Lean 4.36.0. This commit's Lean file is a draft pending compilation. The original Goldberg builds were not rerun for the migration.

Run `lean -DwarningAsError=true FixedCutoff.lean` with the pinned toolchain.
