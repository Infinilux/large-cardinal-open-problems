# Lean status

- `FixedCutoff.lean`: abstract final contradiction from explicit order, orbit, and application-transport hypotheses. No `sorry` or new axioms are written.
- `CommonOrbit.lean`: abstract second inequality contradiction and a small logical fork; the paper game construction itself is not formalized. Both declarations passed Lean 4.36.0 with warnings-as-errors and no axioms on 2026-12-27 UTC+8.
- Neither file is a full formalization of Dimonte's Icarus inner models. The existential forked-game paper proof remains subject to independent mathematical review.
- Toolchain pinned to Lean 4.36.0. The exact committed source blob was independently compiled in the Dot cloud environment with Lean 4.36.0 and warnings-as-errors on 2026-12-27 (UTC+8). The theorem's axiom audit reported no axioms. The original Goldberg builds were not rerun for the migration.

Run `lean -DwarningAsError=true FixedCutoff.lean` and `lean -DwarningAsError=true CommonOrbit.lean` with the pinned toolchain.

## Verified local cloud run

Source commit: `abec26a6ac53ede7a976602203abf6b8bf02856f`; exact blob `0c8eaea53eb537f01b806d65f7e26b6401c44437` matched with `git hash-object`. Official Linux release version `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb` verified. The command `lean -DwarningAsError=true FixedCutoff.lean` exited 0 and printed:

```
'DimonteLD.cutoff_separation' does not depend on any axioms
```

The separate GitHub Actions run [51975056931](https://github.com/Infinilux/large-cardinal-open-problems/actions/runs/51975056931) was blocked before execution by account billing/spending-limit status; this is not a Lean failure. The successful independent cloud run checks the abstract core, not the full set-theoretic constructions.

Second core source commit `9c6322ca3f7389098b99ae1208b31f17e0679084`, blob `a24142cadb225f741fed4d4f9d33fba087641e52`. Cloud command `lean -DwarningAsError=true CommonOrbit.lean` exited 0; axiom reports for `DimonteLDSecond.common_orbit_separation` and `DimonteLDSecond.fork_prefix` both empty.
