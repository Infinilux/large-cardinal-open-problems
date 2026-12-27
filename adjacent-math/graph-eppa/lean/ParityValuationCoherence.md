# Coherent graph EPPA for the same parity valuation witness

[`ParityValuationCoherence.lean`](ParityValuationCoherence.lean) proves
the coherent bound from the paper, extending the ordinary result in
[`ParityValuationEPPA.lean`](ParityValuationEPPA.lean). It keeps the exact
witness cardinality **n·2^(n−2)** for every simple graph with n ≥ 2.

For each induced subgraph, the code lifts its automorphisms by fixing the
outside vertex indices and taking zero flips between two outside indices.
The prescribed flips telescope under composition, proving that the lift
is a homomorphism. For isomorphisms between distinct induced subgraphs,
the code chooses one representative per isomorphism class and conjugates
the loop lift using representative-to-object extensions. It verifies both
extension on the embedded graph and composition for all typed composable
pairs. The groupoid assembly is proved directly in Lean rather than
assumed from the cited coherent-EPPA lemma.

The main endpoint is `GraphEPPA.Parity.coherent_parity_eppa`. The file
does not determine the exact minimum witness size.

## Reproduce

Use Lean 4.36.0 and Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). From a built Mathlib
workspace, with `src` equal to the absolute directory of these files:

```sh
out="$(mktemp -d)"
lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean --root="$2" --trust=0 -DwarningAsError=true \
    -o "$1/ParityValuationEPPA.olean" "$2/ParityValuationEPPA.lean" &&
  lean --trust=0 -DwarningAsError=true "$2/ParityValuationCoherence.lean"
' _ "$out" "$src"
```

Both endpoints print only `propext`, `Classical.choice`, and `Quot.sound`.
