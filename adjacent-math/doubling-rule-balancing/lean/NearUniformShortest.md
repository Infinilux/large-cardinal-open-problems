# Near-uniform worst-case shortest paths

This accompanies the second *exact worst-case shortest-move* family in [the paper proof](../paper/TwoPlayerEqualTargetAndShortestSubcases.md). Here the number of fields is (k), the total is (N=k+r) with (0\le r<k), and entries are positive. A balanced state has every entry one or two. Moves are exactly `DoublingRule.Move` from [AtLeastFive.lean](AtLeastFive.lean); that file supplies the definition but the shortest-path result imposes **no restriction (k\ge5)**.

- `near_uniform_upper`: each legal initial state reaches some balanced state in at most (r-1) moves (natural subtraction).
- `near_uniform_sharp`: the state ((r+1,1,\dots,1)) requires at least (r-1) moves along every legal path to a balanced state.
- `reaches_fair_in_extras`: the constructive upper proof uses the potential `Extras`, the sum of the excesses over two. A move from an oversized field to a field containing one token reduces this potential by exactly one.

Together these prove the optimum worst-case minimum move count (\max(N-k-1,0)). The integral-target (N/k=2^e) family and the general shortest-move question are not covered here.

Lean 4.36.0, no Mathlib, from this directory:

```sh
lean --trust=0 -DwarningAsError=true -o AtLeastFive.olean AtLeastFive.lean
LEAN_PATH=. lean --trust=0 -DwarningAsError=true NearUniformShortest.lean
```

The printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
