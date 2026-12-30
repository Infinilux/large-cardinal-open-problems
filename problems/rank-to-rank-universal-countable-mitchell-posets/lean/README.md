# Induced countable Mitchell orders in Lean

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
