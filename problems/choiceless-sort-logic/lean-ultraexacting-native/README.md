# Ultraexacting cardinals and uniform constant-expansion compactness

Native ZF formalization of the alternative characterization in [`../paper/UltraexactingConstantFamilies.md`](../paper/UltraexactingConstantFamilies.md). It answers Osinski, *Compactness beyond choice and HOD*, [Question 7.4, p. 22](https://arxiv.org/pdf/2609.25291v2#page=22), using the OD-predicate characterization of ultraexacting cardinals in Aguilera–Bagaria–Goldberg–Lücke, *Large cardinals beyond HOD*, [Definition 3.2, p. 8](https://arxiv.org/pdf/2509.10254v1#page=8). Theorem 3.1 of the latter paper supplies the equivalence with its earlier characterization under ZF + DC at λ; that literature result is not presented here as a new formal proof.

## Exact scope

The target is `UltraNative.question7_4_infinite_cardinal` in `UltraexactingNativeODDiagram.lean`:

```lean
theorem question7_4_infinite_cardinal {ω lam ν X : M.Domain}
    (hω : M.IsOmega ω) (hCard : M.IsCardinal J lam)
    (inf : ω = lam ∨ M.mem ω lam) (hν : M.SuccessorOf ν lam)
    (hV : V_d J ν X) :
    UE_d J ω X lam ↔ UniformCP_d J ω X lam
```

Here the ambient set model satisfies `ZF`, `J` is its flat-pair interpretation, λ is any infinite cardinal of the model, and X is its actual V_(λ+1). The left side is the native OD-predicate elementary-self-embedding definition; on the right, the extra vocabulary consists only of constant names on the fixed rank structure, with a jointly OD coded family of increasing theories, each stage satisfiable, and a limit-indexed union satisfiable. Both the formula numbers and the support prefixes range over the model's own codes, not just externally standard finite formulas. The chosen constant assignments, OD definitions, actual elementary diagram, separation and composition are internal sets. No choice, standardness or external well-foundedness assumption on the set model is made. This does **not** formalize the stronger arbitrary-vocabulary compactness claim of `../paper/UltraexactingCompactness.md`.

## Dependencies and build

- Lean v4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`).
- YesMetaZFC, pinned commit `fdf328e5e071457225cbe981b98f7091b7e341b5`.
- No Mathlib dependency. No user axioms, admissions, or `sorry`.

For a fresh standard Lake environment, run `lake update` and `lake build` in this directory. For explicit strict replay, after building the dependency, run the following from this directory (or choose `SRC` to point here and set `BASE_LEAN_PATH` to the output of `lake env printenv LEAN_PATH` in a project containing the exact pinned, built dependency):

```sh
set -eu
SRC="$(pwd)"
BASE_LEAN_PATH="$(lake env printenv LEAN_PATH)"
OUT="$(mktemp -d)"
export LEAN_PATH="$OUT:$BASE_LEAN_PATH"
sha256sum -c SHA256SUMS
for f in UltraexactingRankCodes UltraexactingNativeConstraints \
         UltraexactingCriticalRank UltraexactingNativeFamilies \
         UltraexactingNativeDiagram UltraexactingNativeODDiagram; do
  lean --trust=0 -DwarningAsError=true -R "$SRC" \
    -o "$OUT/$f.olean" "$SRC/$f.lean"
done
```

The six-file order is a linearization of the actual import graph. The final module prints the target's axiom list. `Classical.choice` is a host Lean axiom from standard Lean encoding, not Choice inside the internal ZF model.

## Independent kernel replay

With `leanexport` and `nanoda_bin` on PATH (matching the Lean toolchain), keep the `OUT` and `LEAN_PATH` of the strict replay and run:

```sh
leanexport UltraexactingNativeODDiagram -- UltraNative.question7_4_infinite_cardinal \
  > "$OUT/theorem.ndjson"
cat > "$OUT/nanoda.json" <<JSON
{"export_file_path":"$OUT/theorem.ndjson","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"pp_to_stdout":true,"pp_declars":[],"print_success_message":true}
JSON
nanoda_bin "$OUT/nanoda.json"
sha256sum "$OUT/theorem.ndjson"
```

The independent replay of these frozen sources on the pinned toolchain checked **4,834 declarations with no errors**. Export SHA-256: `07b9a8153c6fa8633e03eeb626f8a7789ce45cf815b483dc8f23f95a58636bbe`. Both kernels accepted only `propext`, `Classical.choice`, and `Quot.sound`. The export checksum is recorded for that precise replay; serialization differences between tool builds need not imply a different mathematical theorem. The paper-note SHA-256 is `9f57494c26369e739a5854e16f666a9fc893610130212ed3ee96fbf19385176f`.
