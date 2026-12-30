# Enayat–Hamkins, Remark 3.8 · Lean 4

[Paper argument, §§1–3](../PaperProof.md) · [Published question, p. 158](https://doi.org/10.1017/jsl.2017.75) · [Preprint Remark 3.6](https://arxiv.org/pdf/1610.02729v2#page=16) · [Lean source](OrdinalColouring.lean)

The question asks about ordinal pairs in **every** model of ZFC. The paper uses ZF. For the canonical internal presentations in §1, `both_colours` shows that each unbounded definable class sees each Boolean colour. `colour_symm` and `canonical` show symmetry and independence from choices of least-index data for a fixed presentation.

## What Lean proves

* `stabilizes` compares an earlier repetition and a later occurrence at the same first disagreement. A nonconstant tail would have opposite colours. `coherent` gives simultaneous agreement on the entire bounded language.
* `minimal_exists` reflects the predecessor formula, then reads all the relevant terms and comparisons at one node. A minimum there gives a minimal new term. The argument assumes no external well-order of the model's ordinals.
* `below` and `old_witness` use the least **rank** of a witness. Minimality supplies an old bound before a node is selected that decides every instance below the bound. This avoids making a uniform choice of witnesses.
* `existential` and `disquotation` prove truth for all assignments by induction on standard formulas. `remark38` feeds the negated defining formula, packed with its parameters, back into the putative truth definition.

## Boundary

`Levels` records internal Separation and Replacement for the canonical theories, first differences and the bound on first occurrences. `Internal` supplies syntax and satisfaction for set structures, reflection for the displayed predecessor formula, a minimum for a nonempty internal set of ordinal values, boundedness of languages, evaluation of relativized formulas, and the least-rank code. Its `represents` field expresses first-order definability on packed codes for a definable class H. It asserts no truth equivalence. The Lean proof derives the truth equivalence and the diagonal contradiction.

The interface uses arbitrary types for internal codes, with an external inductive type only for standard formulas. The construction of these interfaces in each model of ZF, including the parameter-free definability of the canonical presentation, is the paper's background argument. Lean's classical metatheory does not impose choice inside the model. The separate formula-complexity discussion in §4 is outside this check.

## Reproduce in this directory

```sh
lake build
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true OrdinalColouring.lean
lake env leanchecker --fresh -v OrdinalColouring
```

Lean 4.36.0 and Std only. The file prints the axiom dependencies of the main steps.
