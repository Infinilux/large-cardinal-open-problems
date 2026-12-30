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

The formal code for a derived extender is the set of bounded tests (a,B) with a ∈ j(B), for a and B in V indexed below λ. [Membership](Mitchell/Membership.lean) and [OrdinalSeeds](Mitchell/OrdinalSeeds.lean) address the collapse and ordinal generators. The representation change to the exact finite-support domains of Appendix A is a separate set-theoretic identification. The companion does not assert that the appendix has been verified in that presentation. The other [finite-support recovery check](../../../research-audits/MitchellExtenderRecoveryLeanCheck.zip) has its own hypotheses and is independent of this build.

The construction is conditional on the displayed rank-to-rank hypothesis. It makes no consistency, priority or refereeing claim.

## Beyond a single countable order

The following deductions use the same single input extender and preserve its height. They extend the countable-order argument.

* [from_separating_downsets](Mitchell/Cuts.lean) takes a countable family of downsets separating each ordered non-comparison of distinct vertices, together with a colouring by naturals whose fibres are antichains. The code map is injective. Equality of critical points is exactly equality of colours. The proof of injectivity uses the values at missing slots and works even for vertices of the same colour.
* [local_perfect_antichain](Mitchell/Cantor.lean) takes an arbitrary ordinal α below the height. For each binary sequence it gives an extender with the original critical point whose full ultrapower embedding agrees with the original one on V_α. All ordered Mitchell comparisons in the family fail. For each bounded rank, agreement on a fixed finite prefix of bits implies agreement there. Each bit can be decoded from one fixed input to the embedding. These are explicit continuity and inverse continuity statements for the topology of agreement on bounded ranks.
* [simultaneous and all_orders_at_once](Mitchell/Fibres.lean) realize the disjoint union of any family of strict partial orders on ℕ indexed by distinct binary sequences. In particular the family of **all** such relations occurs in one construction. The critical point depends exactly on the natural-number coordinate. Different components have disjoint codes and no cross-component comparisons.

The topological term “perfect” uses the ordinary fact that Cantor space is compact and has no isolated points, and that the bounded-rank topology is Hausdorff. The Lean statement gives the embedding via moduli and bit tests, without importing a topology library.
