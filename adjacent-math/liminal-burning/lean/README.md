# Liminal burning: connected upper bound and sharp path asymptotics

Lean formalization of Section 1 of [PathsAndNearLinearCapacity.md](../paper/PathsAndNearLinearCapacity.md), under its stated **persistent eligibility** convention. Propagation takes place first. The Saboteur reveals exactly the minimum of the capacity and number of still fresh unburned vertices, and the Arsonist may ignite any revealed unburned vertex, even if revealed on an earlier round.

- `LiminalSemantics.lean` models these rules, with the actual finite-horizon quantifiers “for every legal menu, some legal ignition.” Completing a game early is allowed by padding its all-burned state.
- `ConnectedUpper.lean` derives the cut-edge strategy from graph connectivity and proves the additive upper bound `connected_upper`. The first phase exposes every vertex in at most the least (t) satisfying (N+1\le(k+1)t); the second phase uses a prescribed ordinary burning schedule.
- `PathLower.lean` proves the leftmost-available Saboteur strategy and forces (N+1\le(k+1)t) for every true winning horizon (t).
- `PathBounds.lean` proves the complete finite sandwich for the optimal game horizon (b_k(P_N)):
  [
  \left\lceil\frac{N+1}{k+1}\right\rceil
  \le b_k(P_N)
  \le \left\lceil\frac{N+1}{k+1}\right\rceil + \lceil\sqrt N\rceil.
  ]
  The ordinary path schedule is transferred from the verified [strong-path-burning modules](../../strong-path-burning/lean/README.md). The supplementary integer theorem `path_leading` gives
  (N+1\le(k+1)b_k(P_N)) and (J(k+1)b_k(P_N)\le(J+1)N) for every positive integer (J) whenever (N\ge(4J(k+1))^2). This yields the leading coefficient both for fixed (k) and for (k=o(\sqrt N)).

This does not claim exact path values for general capacity, the separate near-linear complexity reduction, or the lower bound under a fresh-menu-only rule. Motivation and source context: [Bonato et al., Between burning and cooling: liminal burning on graphs](https://arxiv.org/html/2505.10727).

## Check

Lean 4.36.0, no Mathlib. Compile `GridGeometry`, `BurningSemantics`, `UniformOrder`, `ExactPath` first in [strong-path-burning/lean](../../strong-path-burning/lean) with the same flags. Then, from this directory:

```sh
export LEAN_PATH=../../strong-path-burning/lean:.
for m in LiminalSemantics ConnectedUpper PathLower PathBounds; do
  lean --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean" || exit 1
done
```

The printed theorem axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
