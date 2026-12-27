# Lean: minimality of the five-point counterexample

`FourPointMinimality.lean` complements the existing five-point,
three-hyperedge counterexample. Use Lean 4.36.0:

```sh
lean --trust=0 -DwarningAsError=true FourPointMinimality.lean
```

* `TreePathHypergraphs.FourPoint.fourPointSupportFromLocalConditions`
  gives an actual simple tree and simple paths for all nonempty hyperedges
  on four points. It assumes Helly, absence of an induced four-cycle in the
  intersection graph (implied by chordality), and a common interval order
  on the whole ground set if that set is a hyperedge. Only this one local
  interval condition is needed in this size. `finiteTreeAcyclic` shows
  the cycle certificate excludes every simple cycle.
* `fewerThanFour` gives the corresponding tree on a ground set of
  zero through three points from Helly alone. The subset-mask bound
  restricts the ground set to the first k points; vertices beyond k
  are isolated and do not occur in the active connecting paths.
* `atMostTwoIntervals` constructs a common vertex order for any two
  hyperedges on any finite ground set. The global path in this order
  represents both hyperedges. The list-permutation statement preserves
  all vertices and distinctness of the input listing.

The checker verifies each listed tree with a connected simple-path
certificate and no cycle, verifies its support table directly by ordered
vertex lists, and rejects every obstruction from an explicit Helly,
induced-four-cycle, or failed common-interval witness. The bitwise
coverage theorem is proved for arbitrary family masks by sound
case-splitting plus closed kernel computation. No external enumerator is
trusted and there are no added axioms. The infinite family and second
seven-point example are not part of this minimality file.
