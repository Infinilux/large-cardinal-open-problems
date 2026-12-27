# Lean: the independent seven-point counterexample

Run with Lean 4.36.0:

```sh
lean --trust=0 -DwarningAsError=true SevenPointCounterexample.lean
```

The theorem `TreePathHypergraphs.SevenPoint.sevenPointCounterexample`
states all three local properties and rejects every symmetric acyclic
adjacency admitting the required six paths. The path witnesses are ordinary
lists of distinct vertices with exact hyperedge membership and consecutive
adjacency, not a particular candidate tree. The chordality proof handles
arbitrary cycle lengths. The final obstruction is checked by enumerating the
finite orders on the two size-five hyperedges and then finding a concrete
cycle in the compulsory union. The listed finite witnesses are all checked
in the kernel; no native oracle or new axiom is used.
