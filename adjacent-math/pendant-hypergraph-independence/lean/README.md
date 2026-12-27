# Exact nonuniform pendant-edge transform (Lean 4)

Formalization of the first §7 subquestion answered in
[the paper proof](../paper/NonuniformPendantTransform.md).

`NonuniformPendant.exactTransform` proves the exact strong independence
polynomial identity for arbitrary finite vertex sets, independently varying
finite attachment lists and independently varying auxiliary sizes. It uses
the actual enlarged hypergraph with fresh tagged auxiliary vertices,
and the exact meaning of strong independence (at most one selected
vertex in each hyperedge). The statement works over any commutative
semiring, hence applies directly over polynomial rings.

`NonuniformPendant.decompose` is the underlying bijection between independent
sets of the expanded hypergraph and a pair of (i) an independent old set and
(ii) independent zero-or-one auxiliary choices at every unselected old
vertex. `NonuniformPendant.factoredTransform` additionally proves the
factored rational-substitution form over any field when the denominators
are nonzero. The polynomial expression does not require this condition.

The separate universal real-rootedness thresholds and fixed-base
classification are not part of this module.

Verified with Lean and Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/PendantTransform.lean
```

The three audited endpoints use only `propext`, `Classical.choice`, and
`Quot.sound`.
