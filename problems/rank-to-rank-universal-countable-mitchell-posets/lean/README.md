# Induced countable Mitchell orders in Lean

[Preprint draft](../paper/Mitchell-CountableOrders.pdf) · [XeLaTeX source](../paper/Mitchell-CountableOrders.tex)

A proof companion for [the countable-order manuscript](../PaperProof.md). The questions are in [Ben-Neria and Müller, §5](https://d-nb.info/1231684151/34#page=10). The two tree orientations are treated explicitly.

## Check

Use the pinned Lean 4.36.0 distribution in this directory. No additional packages are required.

~~~sh
lake build
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false Audit.lean
lake env leanchecker --fresh Mitchell
~~~

## Statements

* [Mitchell.universal and Mitchell.induced_mitchell](Mitchell/Realization.lean) start with one bounded map equipped with the rank and critical-sequence data in Start. They construct a family for a strict partial order admitting an injection into ℕ. Membership is proved in both directions, including on the diagonal.
* [Mitchell.rank_to_rank_universal and Mitchell.from_one_extender](Mitchell/Answer.lean) work with the set universe of [small well-founded trees](Mitchell/Sets.lean). The [I2 hypothesis](Mitchell/I2.lean) gives one elementary embedding into a transitive target covering the rank at the least fixed ordinal above its critical point. The output has common height, distinct codes and pairwise distinct critical points.
* [Mitchell.question_5_1 and Mitchell.question_5_2](Mitchell/Trees.lean) specialize the result to the trees. The abstract countable presentation includes finite orders.

## Proof choices and scope

The proof uses the quadratic slots of the manuscript. [Extraction](Mitchell/Extraction.lean) and [Boundaries](Mitchell/Boundaries.lean) isolate individual factors. [Separation](Mitchell/Separation.lean) uses extraction directly to rule out a forbidden membership. This avoids requiring a global transitivity law for the Mitchell relation.

The formal code for a derived extender is the set of bounded tests (a,B) with a ∈ j(B), for a and B in V indexed below λ. [Membership](Mitchell/Membership.lean) and [OrdinalSeeds](Mitchell/OrdinalSeeds.lean) address the collapse and ordinal generators. The representation change to the finite-support domains of Appendix A is being checked in the same project:

* [FiniteDomain](Mitchell/FiniteDomain.lean), [FiniteEvaluation](Mitchell/FiniteEvaluation.lean), and [FiniteComparison](Mitchell/FiniteComparison.lean) establish least support, actual finite domains, generation by genuine singleton evaluations, and membership/equality tests on common supports.
* [FiniteRecovery](Mitchell/FiniteRecovery.lean) proves identical finite-support codes have identical variable domains, singleton bounds and comparisons. The later general internal recovery in FiniteGraph gives transitive collapse, embedding and target equality, and injectivity of the literal codes, as short consequences rather than a second reconstruction.
* [TargetClosure](Mitchell/TargetClosure.lean) proves that the transitive target can perform bounded definable constructions with arbitrary parameters from that target (not merely parameters in the range of the embedding).

* [FiniteInternal](Mitchell/FiniteInternal.lean) internally defines the finite-support measure-test code by bounded separation from the rank-test code. [FiniteRead](Mitchell/FiniteRead.lean) reads ordinal images and membership of actual singleton evaluations using only the ordinary measures.
* [FiniteGraph](Mitchell/FiniteGraph.lean) proves a bounded formula recovers every rank-map value by a ground ordinal enumeration of a transitive set, finite-measure comparisons and uniqueness of transitive evaluation.
* [FiniteOrder](Mitchell/FiniteOrder.lean) proves the **internal** membership equivalence in every other constructed target and states both original questions in the flat finite-support representation.
* [GroupedOrder](Mitchell/GroupedOrder.lean) treats the actual indexed family of measure-one subsets, grouping the pairs by seed and proving that grouping and flattening preserve target membership. Its `groupedCode_read` is the literal test on `[ν_a]^|a|`. The final `grouped_question_5_1` and `grouped_question_5_2` give both original comparisons (and their duals) for the grouped finite-support codes; no extra structural or closure assumptions were added.

This identifies the actual variable-domain representation and its target membership within the project's well-founded set universe and stated I2 hypothesis. The ultrapower is computed by the bounded-test construction already in the project; its full class embedding and target are recovered from finite-support tests, and singleton evaluations generate its target. It is not a separate formalization of all of classical extender theory. The other [finite-support recovery check](../../../research-audits/MitchellExtenderRecoveryLeanCheck.zip) has its own hypotheses and is independent of this build.

The construction is conditional on the displayed rank-to-rank hypothesis. It makes no consistency, priority or refereeing claim.

## Beyond a single countable order

The following deductions use the same single input extender and preserve its height. They extend the countable-order argument.

* [from_separating_downsets](Mitchell/Cuts.lean) takes a countable family of downsets separating each ordered non-comparison of distinct vertices, together with a colouring by naturals whose fibres are antichains. The code map is injective. Equality of critical points is exactly equality of colours. The proof of injectivity uses the values at missing slots and works even for vertices of the same colour.
* [local_perfect_antichain](Mitchell/Cantor.lean) takes an arbitrary ordinal α below the height. For each binary sequence it gives an extender with the original critical point whose full ultrapower embedding agrees with the original one on V_α. All ordered Mitchell comparisons in the family fail. For each bounded rank, agreement on a fixed finite prefix of bits implies agreement there. Each bit can be decoded from one fixed input to the embedding. These are explicit continuity and inverse continuity statements for the topology of agreement on bounded ranks.
* [simultaneous and all_orders_at_once](Mitchell/Fibres.lean) realize the disjoint union of any family of strict partial orders on ℕ indexed by distinct binary sequences. In particular the family of **all** such relations occurs in one construction. The critical point depends exactly on the natural-number coordinate. Different components have disjoint codes and no cross-component comparisons.

The topological term “perfect” uses the ordinary fact that Cantor space is compact and has no isolated points, and that the bounded-rank topology is Hausdorff. The Lean statement gives the embedding via moduli and bit tests, without importing a topology library.

## Two-level realization theory

[LayeredMitchellTheory.md](../LayeredMitchellTheory.md) gives a further
consequence in the actual grouped support representation.
[LayeredTheory](Mitchell/LayeredTheory.lean) upgrades the countable
separating-downsets theorem and the simultaneous countable-order family
to the literal grouped measures. It also characterizes the countable
downset method for two levels by a countable rectangle cover of the
nonedges. In particular every finite-cylinder-closed relation between
two binary sequence spaces is realized with precisely two critical
points, one per layer; the subset-incidence example has two
continuum-sized antichains and no extra comparisons.

## One universal host and links to application theory

[UniversalMitchellTheory.md](../UniversalMitchellTheory.md) records
a single continuum-sized Mitchell host for every order with a countable
separating-downset family and countable antichain colouring, including
closed orders with such a colouring. [UniversalColored](Mitchell/UniversalColored.lean)
uses iterated masks; it preserves critical-point classes and requires
no well-foundedness or grading. The [application theory](Mitchell/ApplicationTheory.lean)
shows that grouped Mitchell membership, a unique good application
factor, graph membership and bounded readability agree on this
construction. The [dense obstruction](Mitchell/DenseObstruction.lean)
checks a combinatorial consequence of the published bounded-critical
well-foundedness theorem; that external theorem is explicitly an input.


## Beyond pointwise partial orders

[TailAndNontransitiveTheory.md](../TailAndNontransitiveTheory.md)
records the two further extensions. [FamilyQuotient](Mitchell/FamilyQuotient.lean)
gives an exact family-level copy of the dual order P(ω)/Fin, with
countable, cofinally high, disjoint extender families and the
continuum standard example. This is not a pointwise realization of
that example. [Nontransitive](Mitchell/Nontransitive.lean) instead
gives an actual same-height two-edge Mitchell path whose shortcut
fails, by bounded recovery of a rank map from two application graphs.
The general cofinal-orbit argument is shared with Height, avoiding
duplicate least-fixed-point proofs.
