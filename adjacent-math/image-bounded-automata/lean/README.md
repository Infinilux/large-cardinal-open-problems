# Sharp mortality lengths for image-bounded finite automata

Lean formalization of the three-letter construction and its binary encoding in [the paper proof](../paper/SharpMortalityLength.md). This checks finite-state transition semantics, not a bounded search for short words.

| File | Main Lean endpoints |
| --- | --- |
| `SharpMortality.lean` | `shortest_mortality`: for every positive reservoir size (m) and nonempty list of pairwise coprime clock periods at least 2, the shortest mortal word has length exactly (m(P+1)), where (P) is their product. `strongly_connected` and `image_bounded` verify the actual NFA has the advertised properties. |
| `BinaryMortality.lean` | `binary_mortality_bounds`: no binary mortal word has length below (2m(P+1)), and a binary mortal word of length (4m(P+1)+1) exists. The encoding preserves strong connectivity and the bound on singleton images. This does **not** assert the exact binary shortest length. |
| `Families.lean` | `state_enum_length`, `state_enum_nodup`, `state_enum_mem` and binary analogues enumerate the entire finite state set without repetitions. `binary_family_state_lower` gives a fixed-(k) lower bound (|Q|^{k+1}le C_k |w|) for every binary mortal word in an explicit family of unbounded state count. |

The all-words lower bound tracks a synchronized clock age and a reservoir token potential. The arithmetic identity relates a successful deletion to divisibility by the product of the pairwise-coprime periods. A credit for the age accounts for each deletion's full word-length cost. The equal-length upper witness repeats the reset/advance/test block exactly (m) times and empties the full state set. The general pre-existing upper bound for arbitrary image-bounded automata, and the separate all-large-state-count constant in the paper, are not formalized here.

## Check

Lean 4.36.0, no Mathlib, from this directory:

```sh
export LEAN_PATH=.
for m in SharpMortality BinaryMortality Families; do
  lean --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
```

All printed axiom sets are subsets of `propext`, `Classical.choice`, and `Quot.sound`; there are no added axioms or admitted proofs.
