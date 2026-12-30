# Bahrke–Trang Question 1: reaping and countable cofinality under AD

[Question 1](https://arxiv.org/html/2611.14366v1#S2) of *Independent
families under determinacy-like hypotheses* asks whether a cardinal
of countable cofinality can carry a well-orderable reaping family
modulo sets of smaller cardinality under AD⁺. The answer in the
[paper proof](../paper/CountableCofinalitySplitting.md) is negative
already under ZF+AD.

This formalization proves the countable-cofinality case in an
**arbitrary actual model of ZF+AD**, without assuming dependent
choice, standardness of the internal omega, transitivity, or
external well-foundedness. The intended reaping condition is
precisely that for every subset Y of κ, some member x of the family
has either x∩Y or x∖Y of cardinality smaller than κ. Here the family
consists of subsets of κ equinumerous with κ, and it is well-orderable
in the model.

## Exact final theorems

* `BahrkeTrang.splitter_of_no_injection` proves the new
  combinatorial result over ZF from the absence of an injection of
  the model's Hartogs ordinal of omega into its Baire space.
* `BahrkeTrang.AD_no_uncountable_wellorderable_reals` proves that
  determinacy consequence inside the model, rather than assuming
  the original paper's Fact 1.
* `BahrkeTrang.BahrkeTrang_Q1` proves that for each well-orderable
  family as above there is an actual subset Y of κ that splits
  **every** member into two sets both equinumerous with κ.
* `BahrkeTrang.no_wellorderable_reaping` states the corresponding
  impossibility of the exact reaping condition.
* `BahrkeTrang.ZFAD_no_wellorderable_reaping` derives the same
  result directly from the native first-order theory `ZFAD`
  using its canonical ordered-pair interpretation. These are one
  answer to Question 1, not five separate answers.

## Combinatorial proof

The proof uses the model's actual sets, ordinals and function
graphs. In particular, an ordinal subset has a canonical increasing
enumeration. Removing a bounded initial portion of a subset of full
cardinality leaves order type κ, including the finite-ordinal case
of the auxiliary cardinal argument when κ=ω. The growth function
records the least later interval that contains an order-preserving
copy of the given earlier ordinal. The order-type requirement is
essential for singular successor cardinals in ZF.

The set of growth functions is the definable image of the original
well-orderable family. The no-injection consequence of AD makes
this image countable. Using its actual injection into omega,
the construction bounds finitely many function values at each
argument and takes the least bound. An actual internal omega
recursion gives an increasing diagonal sequence. Even- and
odd-indexed intervals then split every member in full cardinality.
The proof of full cardinality uses increasing enumerations and
not merely an arbitrarily large finite number of points.

## Determinacy bridge

The development also proves the determinacy fact about
well-orderable sets of reals used in the paper.

* Actual natural-number strategies and their compatible plays
  are interpreted using YesMetaZFC's `AD_d` and `Gm_follows_d`.
  The combined play of two strategies exists by internal ordinal
  recursion and is unique by its least differing internal index.
* A fixed strategy has at least as many compatible plays as there
  are Baire reals. If Baire space were well-orderable, an internal
  ordinal enumeration of all strategies for both players would
  permit canonical selection of a fresh losing play for each. The
  resulting actual set of selected plays produces an undetermined
  game, contradicting AD.
* In the perfect-set game, player I offers coded finite binary
  stems; player II selects a bit. A first-player winning strategy
  produces an injection of the binary real space into the
  candidate set. If the second player wins, each real in the
  candidate set has a finite blocking history, and each finite
  history blocks at most one real. Choosing the least history
  code gives an injection of the candidate set into omega.
* The actual graph of a Baire real admits a binary characteristic
  function using a fixed internal injection of omega×omega into
  omega. Applying the game to the range of a hypothetical
  Hartogs-to-Baire injection contradicts either non-well-orderability
  of Baire or Hartogs' theorem.

This is the countable-cofinality result asked by Question 1. The
separate larger-cofinality generalization in the paper proof and
Question 3 are not formalized here.

## Reproduction

Lean 4.36.0, using the pinned YesMetaZFC dependency:

```sh
lake update
lake --no-cache build
lake env lean --trust=0 -DwarningAsError=true CountableCofinalitySplitting.lean
```

The five theorem axiom checks all report only Lean's standard
logical foundations, `propext`, `Classical.choice`, and
`Quot.sound`. The metatheoretic classical choice axiom is not
an internal choice principle of the modeled set universe.
No `sorry` placeholders or custom axioms are used.

Dependency: [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC), commit
`fdf328e5e071457225cbe981b98f7091b7e341b5` (Apache-2.0).
