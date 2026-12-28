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
