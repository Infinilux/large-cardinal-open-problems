# Universal upper bound and matching binary families

This completes the exponent part of the question in [the paper proof](../paper/SharpMortalityLength.md). The upper bound is for an arbitrary finite nondeterministic transition relation, not just the explicit clock automata.

- `FiniteNFAMortality.short_continuation` shows that a singleton image in any mortal (k)-image-bounded automaton can be killed in at most (N^k) additional moves. Consider a shortest continuation. All its proper-prefix images are nonempty, and equality of two of them lets one delete the intervening interval. Each image can be encoded by a length-(k) tuple of original states (repeat any element of the image to pad its canonical list), giving at most (N^k) distinct proper prefixes.
- `FiniteNFAMortality.shortest_universal_upper` implements the full (N^{k+1}) bound by killing singleton images one by one. The theorem proves existence of an actual shortest mortal word with that bound.
- `ClockMortality.sharp_binary_exponent` joins this universal bound to the formalized binary lower construction and exact binary state enumeration. For any fixed (k>0), it gives strongly connected (k)-image-bounded binary NFAs of unbounded state size (N) whose shortest mortal word has length between (N^{k+1}/C_k) and (N^{k+1}), with (C_k) independent of the family index.

## Reproduce

Lean 4.36.0 and only the standard library. From this directory:

```sh
export LEAN_PATH=.
for m in SharpMortality BinaryMortality Families UniversalUpper SharpExponent; do
  lean --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
```
