# Power-of-two targets: exact worst-case shortest paths

This proves the first *exact worst-case shortest-move* family in [the paper proof](../paper/TwoPlayerEqualTargetAndShortestSubcases.md). For a good pair with (k>0) fields and equal target (n=2^e), the exact worst-case minimum number of legal moves is ((k-1)e). As in the source, “good” means that each legal initial state has some finite path to the equal target; no bound is assumed.

- `power_two_upper`: for each valid state with no nontrivial common odd divisor, it constructs a path of length at most ((k-1)e). Any fairable state has this divisor property, because legal moves preserve all common divisors and an odd divisor of (2^e) must be one.
- `power_two_sharp`: the explicit state ((k2^e-k+1,1,\dots,1)) needs at least ((k-1)e) moves. The sum of deficits ((e-\lfloor\log_2(x)\rfloor)_+) can fall by at most one along a move.
- `power_two_good_pair_exact`: the joint upper and lower theorem for good pairs.

Each parity-elimination round takes at most (k-1) moves. Two distinct odd entries can be combined in one move. If the odd entries all equal (u), interacting with an even entry different from (2u) creates unequal odd entries and the next move can combine them; such an even entry must exist whenever needed.

Lean 4.36.0, no Mathlib, from this directory:

```sh
lean --trust=0 -DwarningAsError=true -o AtLeastFive.olean AtLeastFive.lean
LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NearUniformShortest.olean NearUniformShortest.lean
LEAN_PATH=. lean --trust=0 -DwarningAsError=true PowerOfTwoShortest.lean
```

The axiom reports are limited to `propext`, `Classical.choice`, and `Quot.sound`.
