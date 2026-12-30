# Finite-vertex Dowker persistence, Open Problem 1.3

Source: Frías–Segovia-Dominguez–Chen–Gel in [Aksoy et al., Seven open problems in applied combinatorics, OP 1.3(i),(ii)](https://arxiv.org/pdf/2303.11464#page=7). [Candidate proof in this repository](https://github.com/Infinilux/xiaoti-kuangzuo/blob/c9f5014427137597c7a6edad42c8de2ca20e95b2/adjacent-math/metric-graph-dowker/paper/CycleObstructionAndPersistenceBound.md).

* `Chains.lean`: literally weighted oriented simplicial edge chains, evaluation, boundary and first-cycle filling by triangle boundaries; coning identity and relative filling over any integer module (in particular any coefficient field's additive group).
* `FourCycle.lean` and `BarcodeBounds.lean`: unit cycle C4's exact adjacency and shortest-path metric, its nonzero Rips H1 cycle at threshold one, and **zero Dowker H1 for every landmark set and every scale** (also generic ordered-field scales in `dowker_four_cycle_all_scales`). Thus OP1.3(i)'s existence assertion fails even for the unit four-cycle of cycle rank one. No finite-landmark selection can rescue it.
* `PathHomology.lean`, `MetricPaths.lean`, `PersistenceBound.lean`: actual path chains, pushforward under arbitrary vertex maps including collapsed edges, shortest-walk diameter and closed-walk half-length diameter (via complementary arcs), graph-cycle basis expansion, chain replacement by paths, and the Rips vanishing / Dowker inclusion-zero theorems in the paper proof. Metrics are generic linearly ordered fields (not just rational), so the argument covers real positive edge weights given the usual shortest-path metric interface. The cycle-basis assumption is its spanning property; the shortest-path metric assumption is that every path has length at least the metric distance and a minimizing path exists.
* `BarcodeBounds.lean`: any actual positive-length interval obeying the defining barcode survival property has the verified lifetime bound. Matching every interval to the diagonal costs at most M/4 + epsilon/2, giving the desired bottleneck upper-bound witness for (ii), without requiring (i). The standard persistence interval decomposition theorem and construction of the entire persistence module/metric are not formalized; instead the exact survival interface and diagonal matching cost are explicit. No claim of a completed formalization of the general persistence library.

Reproduce with Lean 4.36.0 and Std only:

```sh
export LEAN_PATH=.
for module in Chains FourCycle PathHomology MetricPaths PersistenceBound BarcodeBounds; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$module.olean" "$module.lean"
done
leanchecker --fresh BarcodeBounds
```

All endpoint audits use standard Lean axioms only, no sorry or native-decision axioms.

See [LANDMARKS.md](LANDMARKS.md) for the OP1.4 witness-containment homotopy theorem, same-radius C6 obstruction, and weight perturbation interleaving.
