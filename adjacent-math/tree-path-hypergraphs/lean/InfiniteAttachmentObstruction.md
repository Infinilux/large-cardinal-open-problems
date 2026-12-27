# Lean: the infinite attachment-obstruction family

Run with Lean 4.36.0:

```sh
lean --trust=0 -DwarningAsError=true InfiniteAttachmentObstruction.lean
```

- `TreePathHypergraphs.Attachment.representedIffBipartite`: the actual
  family consisting of the two-point core, its one-vertex extensions,
  and its extensions by source edges has a common tree path support
  exactly when the source graph is bipartite.
- `nonbipartiteObstruction`: every nonbipartite loopless source
  relation produces a family satisfying all three local conditions
  without such support.
- `arbitrarilyLarge`: the triangle with any number of isolated source
  vertices gives unboundedly large finite examples.

The proof uses the two core vertices and the triangle/branching
obstruction from the paper, not finite searches or assumptions on the
support tree beyond the usual simple, connected, and acyclic conditions.
The local-order theorem means actual consecutive sublists of a complete
vertex ordering of each member. `pathOnIffExact` checks that list
permutation is exact vertex-set representation for distinct vertices.
All listed theorems use only the standard Lean axioms.
