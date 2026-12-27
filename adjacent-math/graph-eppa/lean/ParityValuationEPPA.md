# Exact parity-valuation witness for ordinary graph EPPA

`ParityValuationEPPA.lean` verifies the ordinary EPPA bound in
[`ParityValuationWitness.md`](../paper/ParityValuationWitness.md). Given a
Mathlib simple graph on `Fin n`, for n ≥ 2, it explicitly constructs a
single simple witness graph with **exactly n·2^(n−2) vertices**, an induced
embedding, and a witness automorphism extending every isomorphism of two
induced subgraphs. The key statement is
`GraphEPPA.Parity.parity_eppa`.

The proof uses ZMod 2-valued functions with a zero diagonal. An explicit
finite bijection counts the affine parity fibers; a symmetric flip matrix
with zero diagonal is extended on the unused pairs by the center-and-spokes
construction. Translation and reindexing give an actual bijection of the
witness graph, with both directions of adjacency preservation checked.
There are no placeholders or numerical tests standing in for these proofs.

This file concerns **ordinary EPPA**. A coherent assignment of extensions
and the exact optimal witness size are not claimed by this endpoint.

## Reproduce

From a built Mathlib v4.36.0 workspace with Lean 4.36.0
(Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), use:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/ParityValuationEPPA.lean
```

`#print axioms` lists only `propext`, `Classical.choice`, and `Quot.sound`.
