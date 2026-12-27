# A dense real subspace that is not CT₃ — Lean 4

This formalizes the complete counterexample in [DenseSubspaceCounterexample.md](../paper/DenseSubspaceCounterexample.md), answering Yang–Wu, *Axioms of Continuous Separation*, v2 PDF Problem 9.1 (HTML Problem 9.50) negatively.

- `ContinuousSeparation.dense_rationalInterval`: the actual subspace ℚ ∪ [0,1] is dense in ℝ.
- `ContinuousSeparation.not_CT2_rationalInterval`: that subspace is not CT₂.
- `ContinuousSeparation.CT3_implies_CT2`: for any T₁ space, restricting the second argument to singletons gives the implication.
- `ContinuousSeparation.dense_real_not_CT3`: the exact existential counterexample to the original question.

The output topology is induced from Mathlib’s Vietoris topology on the powerset, restricted to **nonempty closed** sets; both separation domains are actual subspace types. No replacement by a metric on closed sets is made. The proof uses irrational-endpoint clopen intervals to fix exterior membership, continuity of the minimum of the nonempty interval fibers to reach an intermediate-value contradiction, and the density of negative rationals at zero for the final obstruction.

## Reproduce

Use Lean 4.36.0 and a Mathlib v4.36.0 checkout. From the Mathlib root, with `DIR` the absolute directory containing this Lean file:

```sh
lake exe cache get Mathlib/Topology/Sets/VietorisTopology.lean \
  Mathlib/Topology/Instances/Irrational.lean Mathlib/Topology/Instances/Real/Lemmas.lean \
  Mathlib/Topology/Algebra/Order/Archimedean.lean
lake env lean --root="$DIR" --trust=0 -DwarningAsError=true "$DIR/DenseSubspaceCounterexample.lean"
```

The final axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. There are no placeholders and no project-specific axioms.

