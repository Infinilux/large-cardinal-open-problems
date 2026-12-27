# Exact C₃ □ C₃ parity-orientation classification

`TorusThree.lean` formalizes the q=3 case of `paper/SmallTori.md`
with core Lean 4.36.0. Vertices are numbered `3*i+j` for column i,
row j. A Boolean parity pattern has nine entries; true requires
odd indegree.

- `ParityTorus.torus_three_iff` classifies all 512 prescribed patterns.
  A topological vertex order exists exactly when the odd set has even
  size, the even set has at least two vertices, and the even set is
  not one of the six entire rows or columns.
- `ParityTorus.orientation_three_iff` states the same result for the
  orientation constructed by directing actual graph edges along a
  vertex order. `orients_edge` and `no_directed_cycle` verify its
  orientation and acyclicity properties. `incoming_eq_indegree`
  identifies the count of incoming arcs with the earlier-neighbor
  count, not just an abstract parity constraint.
- `ParityTorus.odd_count_even` proves the parity necessity by
  invariance of total indegree under permutation of the order;
  it is not inferred by search.
- The residual finite check uses soundness and completeness of
  recursively trying all legal next vertices. Its small reduction
  blocks are checked by the Lean kernel rather than a native oracle.

The parameterized extension to q>3 in the paper is not part of this
module.

Run:

```sh
lean --trust=0 -DwarningAsError=true TorusThree.lean
```
