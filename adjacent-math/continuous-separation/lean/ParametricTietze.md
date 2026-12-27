# Parametric Tietze extension for Vietoris compact graphs

Source: the Tietze section of `../paper/CT4MetrizabilityAndTietze.md` (Yang–Wu PDF v2 Problem 9.6, HTML 9.55). This module proves the extension step once the base is metrizable. It does not establish that CT₄ implies metrizability.

`parametric_tietze` constructs a single real-valued continuous extender on the product of the actual nonempty-compact graph hyperspace and the base space. A graph is a nonempty compact subset of the base × ℝ with at most one value over each base point. The parameter topology is the restriction of mathlib's full Vietoris topology, shown by mathlib to be induced by the Hausdorff metric in the metric case. `graphOf` represents any continuous function on a nonempty compact domain, including any nonempty closed subset of a compact base space. `parametric_tietze_Icc` gives the closed-interval-preserving version.

Instead of separately selecting an extension per graph or invoking Michael's selection theorem, the proof uses ordinary Tietze once on the entire metrizable product. The universal domain is closed, and graph evaluation there is continuous: for a specified open range neighborhood, the projection of the compact set of bad graph values is closed and can be avoided locally, giving an upper Vietoris neighborhood of permissible parameters.

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/ParametricTietze.lean
```

All audited results use only `propext`, `Classical.choice`, and `Quot.sound`.
