# Lean verification: uniform coanalytic separator argument

`UniformSeparator.lean` checks the general pointclass argument in [the proof draft](../PaperProof.md), §2, for arbitrary types:

- `uniform`: from the two required pullbacks of the universal predicates, universality on triples, inverse-image closure, the disjoint reduction property and pair semi-completeness, constructs one map before a separator is given. For each admissible separator it then obtains a single parameter simultaneously reducing every section of the universal predicate.
- `complete_of_uniform`: uses universality on single variables and closure of continuous maps under sections to deduce completeness for each separator.

Predicates represent pointclasses; continuity is an explicit predicate on maps. The hypotheses are precisely the background operations and transported pair semi-completeness used in §2. This does not construct the universal coanalytic sets, prove the coanalytic reduction or complete-pair theorem, or formalize the topology of Baire/tree space. Thus it checks the novel diagonal inference, conditional on the cited descriptive-set-theoretic input, rather than independently proving all of Goh's Problem 5 over ZFC.

Lean 4.36.0, Std only:

```sh
lean problems/goh-coanalytic-separator-uniform-diagonal/lean/UniformSeparator.lean
```

Both theorems report no axiom dependencies (including no `sorryAx`).
