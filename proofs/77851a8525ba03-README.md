# Simultaneous 0120 and 0121 avoidance: verified transfer recurrence

This standalone Lean 4 module proves exact counting by the compressed generating
tree in [the paper](../Simultaneous0120And0121.md). No Mathlib is required.

`SimultaneousPatterns.exact_enumeration` states that, for every length, the
transfer computation counts precisely the ascent sequences whose first entry is
zero and whose subsequences avoid both patterns. The independent raw enumeration
uses concrete natural-number entries and the original ascent cap. The proof
checks exact membership, the absence of duplicate words, the legality of
extensions, the initial binary phase, and preservation of transition
multiplicities after switching to the bit labels. The empty word is also counted
by `SimultaneousPatterns.compressedCount`.

`SimultaneousPatterns.ordinaryGenerating_coefficients` proves the paper's
explicit binomial-weighted transfer formula for every coefficient. The
definition of the binomial coefficients has the usual initial and Pascal
identities, and `step_size_bound` proves the finite bound on transfer labels.
The presentation in terms of formal matrix inverses, the logarithmic
asymptotic estimate, and non-P-recursiveness are not formalized.

Verified with Lean 4.36.0:

```sh
lean --trust=0 -DwarningAsError=true SimultaneousPatterns.lean
```
