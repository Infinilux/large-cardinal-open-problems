# Sharp leading lower estimate and exact one-dimensional case

Companion modules to the [uniform order bounds](README.md):

- `SharperLower.lean` proves `sharp_leading_lower`: for every completed legal schedule of length (t) in dimension (d), ((d+1)n^d\le 2^d(t+1)^{d+1}). Equivalently (t+1\ge ((d+1)/2^d)^{1/(d+1)}n^{d/(d+1)}); the additive one gives the sharp fixed-dimension lower leading constant. The proof telescopes an elementary finite-difference inequality and does not invoke integrals. Matching this leading constant from above is not asserted here.
- `ExactPath.lean` proves `path_burns_iff` and `path_number_iff`: for positive (n), the true minimum for a single path is the least (t) with (n\le t^2). Both directions use the same actual ignition and propagation semantics as the d-dimensional result.

After compiling the three modules in [README.md](README.md) with Lean 4.36.0 and the same strict options:

```sh
export LEAN_PATH=.
for m in SharperLower ExactPath; do
  lean --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
```

The printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
