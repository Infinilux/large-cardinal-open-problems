# Eleven-vertex adjacency-generator counterexample

[Original paper, Remark 7.4](https://arxiv.org/html/2612.29991v1#S7): does an eleven-vertex graph give excess greater than three for 4-adjacency dimension after adjoining one universal vertex?

`ElevenVertex.lean` answers this existence subquestion affirmatively. It defines ordinary finite simple graphs, the three-valued adjacency distance, generator subsets and the minimum-size property. The graph from the accompanying manuscript has exact dimension 8, and its join has exact dimension 12. The lower bound 8 follows from two disjoint separating sets, and the lower bound 12 from four mandatory separating sets covering every vertex. All finite certificates are proved by kernel-reduced `decide`, not native evaluation or an external search.

The endpoint is `SingleVertexJoin.remark_7_4`. It does not formalize the paper's exclusion of smaller orders, nor the separate exact-excess and uniform-linear-bound questions.

With Lean 4.36.0:
```sh
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o ElevenVertex.olean ElevenVertex.lean
LEAN_PATH=. leanchecker --fresh ElevenVertex
```

The endpoint's axiom audit lists only `propext` and `Quot.sound`.
