# Elekes–Pálfy Question 14.9: Cantor-cube tests and compact universal Baireness

**Source.** Márton Elekes and Máté Pálfy, *On various notions of universally Baire
sets and reflection of non-Baire property in Cantor sets*, [arXiv:2610.36265v2,
Question 14.9, printed p.49](https://arxiv.org/pdf/2610.36265v2#page=49), §14.
Definition 1.1 tests the property of Baire of inverse images by all continuous
functions from a designated class of spaces to a Polish target. The question asks
whether compact-universal Baireness equals universal Baireness for Cantor cubes
of every cardinality with the ordinary product topology.

## Checked statements

* `CantorCube.all_cubes_iff_nat`: in ordinary classical Mathlib, for every
  metric target and set, all arbitrary-cardinality Cantor-cube tests are exactly
  the single countable Cantor-cube test. The cube index universe is arbitrary.
* `CantorCube.compact_implies_all_cubes`: every compact-universally Baire set
  passes all Cantor-cube tests, since each cube itself is compact.
* `CantorCube.question14_9`: under the explicit mathematical hypothesis
  `Cardinal.continuum = Cardinal.aleph 1` (CH), an actual subset of the Polish
  unit interval passes every Cantor-cube test but fails a compact-space test.
  The quantification over both the indices and the compact spaces is universe
  polymorphic; the compact witness is transported by ULift when needed.

This is a **negative answer in ZFC+CH**, hence a countermodel to the proposed
universal equivalence relative to consistency of ZFC. The result is not claimed
to construct a counterexample in every model of ZFC or to prove both directions
of independence. Specifically, it does not claim to resolve the stronger
unconditional Question 14.3 of the source. The source's Example 4.9 already
identifies Sierpiński sets as Polish-universally Baire but not compact-universally
Baire under CH. Our formalization proves the needed consequences independently
rather than making that example or a general compact-to-Lebesgue theorem an
extra assumption.

## Proof organization

1. `CubeFactorization.lean`: actual compactness of the Boolean product gives
   finite control for every prescribed output error, hence countable control.
   The resulting factor map is continuous by explicitly extending assignments
   by false on omitted coordinates. Restriction is a continuous open map; its
   inverse images preserve the actual Mathlib `BaireMeasurableSet` predicate.
2. `SierpinskiCH.lean`: genuine well-founded recursion on the first
   uncountable ordinal, using the cardinal bound for the Borel sigma algebra.
   At each stage choose two distinct points in the specified positive Borel
   set avoiding the earlier countable selection and null-set restrictions.
   The resulting Sierpiński set and its complement both meet every positive
   Borel set. For a continuous map from the countable cube, a null G-delta
   contains the image of a countable dense set, so the inverse image of the
   Sierpiński set agrees modulo the residual filter with a Borel set.
3. `MeasureStone.lean`: actual compact Hausdorff space of truth assignments
   to all Borel sets arising from ultrafilters extending the measure's
   almost-everywhere filter. It is the continuous image, in a Boolean product,
   of a closed subspace of the Stone space of all ultrafilters. Its
   continuous limit map uses compactness of the target, and every positive
   Borel-clopen test has positive-measure compact image. All finite Boolean
   tests form a genuine clopen basis.
4. `CompactBaireCounterexample.lean`: from a dense open set obtain a clopen
   test contained in it with arbitrarily small discarded measure using a
   maximal disjoint family of positive Borel tests. Such a family is countable
   by finite measure. Summing small discarded measures for countably many
   dense open sets then gives a positive subtest disjoint from any meagre set.
   On its positive compact image the selected set and its complement both
   occur, ruling out residual equality with an open set. This supplies the
   explicit continuous compact test that fails Baireness.

## Reproduction

Lean 4.36.0, Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In a matching Mathlib environment
use a fresh output directory included at the start of LEAN_PATH, and
compile the four files in the order above, e.g.
`lean --trust=0 -DwarningAsError=true -R "$SRC" -o "$OUT/$MODULE.olean" "$SRC/$MODULE.lean"`.
The final module prints the axiom dependencies of both principal endpoints.
Only the three standard classical Lean axioms
`propext`, `Classical.choice`, `Quot.sound` occur; CH is an explicit theorem
hypothesis, not a new axiom. No `sorry`, custom axiom, or assumed key implication
is used.
