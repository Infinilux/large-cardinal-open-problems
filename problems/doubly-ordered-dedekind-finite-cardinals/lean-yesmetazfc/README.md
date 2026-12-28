# Shen–Zhou Question 16: power Dedekind-finite cardinal obstruction

The question in Shen–Zhou, *On the ordering of surjective cardinals*,
Z. Math. Logik Grundlag. Math. 72 (2026), 225–230,
[DOI 10.60866/CAM.262](https://doi.org/10.60866/CAM.262),
Question 16 (p. 229), corresponds to
[arXiv:2507.04028v1, Question 14 (p. 5)](https://arxiv.org/pdf/2507.04028v1#page=5).
It asks whether an arbitrary doubly ordered set can be embedded into
the two relations on Dedekind-finite cardinals or even on
power Dedekind-finite cardinals in a ZF extension.

This package formalizes the **negative answer to the stronger
PDFCard clause**. It does not formalize the positive first clause
about ordinary Dedekind-finite cardinals, its permutation-model
construction, or its Jech–Sochor transfer. The implication from
power Dedekind finiteness to dual Dedekind finiteness was already
recorded by Goldstern (Remark 1.3 of
[A Note on Superamorphous Sets and Dual Dedekind-Infinity](https://arxiv.org/pdf/math/9504201v1#page=2)).
We explicitly credit it; the application to the original question
is a two-point obstruction.

* `PowerDedekindFinite.lean` proves that a non-surjective injection of
  any set into itself generates an actual injection from the model's
  omega by iteration, then applies this to the inverse-image operator
  on the actual powerset of X. If a surjection X→X were noninjective,
  its inverse-image map would be injective and would omit a singleton.
  This contradicts power Dedekind finiteness.
* `SurjectiveOrder.lean` uses the source's direction of the ordering:
  X ≤* Y means a partial surjection from Y onto X. For nonempty
  targets, totalization uses a single target element; the empty cases
  are checked separately. Mutual partial surjectivity of power
  Dedekind-finite sets implies their actual equipotence. In fact only
  the first set needs to be power Dedekind finite.
* `PDFEmbeddingObstruction.lean` constructs the actual two-element
  doubly ordered set with equality as its partial order and full
  relation as its preorder. It proves that every instance of this
  fixed finite shape fails to admit a PDFCard realization. A
  realization is coded by set representatives of the cardinalities
  with the exact two comparison relations. On the two-element
  ground order, taking the representatives requires only finite
  choice; the direct theorem `no_two_pdf_cardinals` rules out any two
  representatives with the required comparisons, without assuming a
  simultaneous choice function. Thus no ZF extension can realize the
  fixed ground shape as requested.

## Endpoints

`ShenZhou.two_point_obstruction` constructs the marked counterexample
inside each actual ZF model.

`ShenZhou.q16fixedpdfnegative_derives_ZF :
Derives ZF q16FixedPDFNegativeSentence` expresses that the fixed
two-element shape exists and **every** instance of it has no such
realization. `q16pdfnegative_derives_ZF` gives the more general
existential non-universality sentence. All quantified sets, functions,
powersets, finite relations, and omega iterations belong to the
arbitrary model; no internal AC or DC is assumed.

## Reproduction

With Lean 4.36.0 and the pinned YesMetaZFC dependency:

```sh
lake update
lake --no-cache build
lake env lean --trust=0 -DwarningAsError=true PowerDedekindFinite.lean
lake env lean --trust=0 -DwarningAsError=true SurjectiveOrder.lean
lake env lean --trust=0 -DwarningAsError=true PDFEmbeddingObstruction.lean
```

The endpoints have only standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`; no custom axioms
or admitted proofs. Host classical reasoning never supplies an
internally required choice.
