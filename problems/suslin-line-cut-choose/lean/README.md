# Stone–Čech cut-and-choose games (Problem 7.2)

Exact formalization of Chiozini–Csernák–Soukup, *Cut-and-choose games in topological spaces*, [arXiv:2510.05754v3, Definition 1.1 and Problem 7.2](https://arxiv.org/pdf/2510.05754v3#page=16). Both ordinal-valued invariants of the Stone–Čech remainder of the discrete naturals equal the initial ordinal of the continuum, without CH or other additional cardinal-arithmetic hypotheses.

The endpoint `CubeGames.problem72` is about the actual Mathlib space `OmegaStar`, the subtype of `StoneCech ℕ` excluding the embedded copy of ℕ. The strategies are arbitrary adaptive ordinal-length open-set queries; the outcome and both win conditions are defined from all binary answer histories. The proof constructs a continuous cube quotient via a genuine independent family and free ultrafilters, establishes irreducible compact restrictions, carries out well-ordered adaptive recursion, and exhibits a fixed parity target that defeats every shorter strategy. The upper bound enumerates the actual basic clopens.

Compile in this order with Lean 4.36.0 and Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

1. IrreducibleCube.lean
2. CubeGameRecursion.lean
3. CubeParityTarget.lean
4. IndependentNaturalFamily.lean
5. StoneCechCutAndChoose.lean

The independent strict replay compiled in a fresh output directory with --trust=0 -DwarningAsError=true. All three printed endpoints use only propext, Classical.choice, Quot.sound. This settles Problem 7.2, not the other open questions in the paper.

## Problem 7.4: all Baire spaces

The same paper's [Problem 7.4](https://arxiv.org/pdf/2510.05754v3#page=16) asks for the set-membership number for every Baire space. The exact endpoint `BaireGames.problem74` computes both numbers for the actual countable product of an arbitrary discrete alphabet A in the ambient set universe: for |A| > 1 both equal the initial ordinal of max(aleph_0, log_2 |A|), otherwise both are zero. This includes singular cardinals without cardinal-arithmetic assumptions.

After the first five modules, compile:
6. StationarySplitting.lean
7. StationaryPrefixTree.lean
8. StationaryClosureClub.lean
9. StationaryClosedReflection.lean
10. StationaryBaireGameLower.lean
11. BaireGameGeneral.lean
12. AllBaireSpaceInvariants.lean

The lower bound uses actual Ulam stationary splitting, Fodor's lemma, closed reflection, adaptive history recursion, and finite-length game obstruction. The upper bound uses explicit product queries. The complete twelve-module dependency chain was independently recompiled in a fresh directory under the same strict flags, exit 0; all four P7.4 audit endpoints have only standard axioms.
