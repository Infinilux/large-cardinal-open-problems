# Tachtsis, Remark 5.10: internal ZF proof

The file [WellOrderableUltrafilterNoIteratedCountableCover.lean](WellOrderableUltrafilterNoIteratedCountableCover.lean)
formalizes the result of the [paper proof](../paper/WellOrderableUltrafilterNoIteratedCountableCover.md).
It uses Lean 4.36.0 and the pinned YesMetaZFC library.

Every theorem is about an arbitrary first-order model `M.Models ZF`. No
internal axiom of choice, transitivity, external well-foundedness or standard
natural numbers are required. The ultrafilter, well-order, function graphs,
internal omega, powerset, and covers are all actual objects of this model.
In particular, the two successive intersections at each stage use a definable
least-index rule and ZF's internal recursion theorem, rather than selection
of an external countable sequence of witnesses.

* `no_cofinal_sequence`: a least ordinal length of a cofinal base sequence
  has no internally cofinal omega sequence.
* `double_cover_bounded`: each two-fold countable union has a strict bound
  below that ordinal, using Replacement on uniquely defined bounds.
* `Tachtsis_Remark_5_10_family`: a free ultrafilter with a well-orderable
  base excludes a double countable-union cover of the literal internal
  powerset of omega. Countable families may be finite or empty, and no
  simultaneous enumeration of inner families is assumed.
* `Tachtsis_Remark_5_10_real_family`: the result transfers to any internal
  real representation admitting the standard internal injection from the
  powerset of omega.
* `Miller_model_family_consequence`: the published double-cover property
  of Miller's variant of the Feferman–Lévy model (Miller, Appendix,
  Theorem 9.2) implies failure of the well-orderably-based free ultrafilter
  assertion. The prior forcing construction is not reproved here.

The real-code representation is the customary powerset-of-omega one.
The separate transfer lemma handles other real representations via their
standard ZF injection; no new construction of Dedekind or Cauchy real numbers
is included.

## Reproduction

From this directory, with Lean 4.36.0 installed:

```sh
lake update
lake build
lake env lean --trust=0 -DwarningAsError=true WellOrderableUltrafilterNoIteratedCountableCover.lean
```

The file prints the axioms of its principal theorems. They depend only on
Lean's standard logical foundations (`propext`, `Classical.choice`,
`Quot.sound`). The metatheory's classical logic does not confer the
axiom of choice on the modeled universe, whose only theory hypothesis is ZF.

Dependency: [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC), commit
`fdf328e5e071457225cbe981b98f7091b7e341b5`, Apache-2.0.
