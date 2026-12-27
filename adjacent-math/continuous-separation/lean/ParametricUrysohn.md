# Parametric Urysohn separation for CT₄ spaces

Source: `../paper/ParametricUrysohn.md`, the Urysohn portion of Yang–Wu Problem 9.6 (PDF v2; HTML 9.55). This file does not formalize the Tietze extension portion or the CT₄ metrization theorem.

`parametric_urysohn` states that if a T₁ space has a continuous CT₄ closed-cover separator, then it has a single map into the actual unit interval that is jointly continuous in the two disjoint nonempty closed sets and the evaluation point. The hyperspace is the subtype of nonempty closed subsets in mathlib's genuine powerset Vietoris topology. The values are exactly zero on the first set and one on the second.

The proof reuses mathlib's verified general dyadic Urysohn construction. It does not apply ordinary normality to the product. Instead, on the parameter×space product, (C) and (U) are sandwiched by the incidence sets of continuous closed-set families. The CT₄ selector produces intermediate families (R,L) with (R ∪ L) covering each fiber. The open incidence complement (V=R^c) and its closure are sandwiched by the two new disjoint pairs. This proves the interpolation hypothesis required by the dyadic engine. The incidence-closedness helper derives normality of the base space from CT₄ and uses actual upper Vietoris neighborhoods.

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

```sh
lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/ParametricUrysohn.lean
```

All audited results use only `propext`, `Classical.choice`, and `Quot.sound`.
