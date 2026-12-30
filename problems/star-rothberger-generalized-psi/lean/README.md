# Generalized Ψ-space star-Rothberger problem 4.25

This package formalizes the relative negative answer to Alam–Chandra, *Star selection principles in an uncountable setting*, [arXiv:2611.40859v1, Problem 4.25](https://arxiv.org/html/2611.40859v1#S4). The source asks whether an almost disjoint family satisfying the indicated cardinal-invariant hypotheses must yield a non-star-Rothberger generalized Ψ-space.

The endpoint `PsiStar.problem425` constructs an actual almost disjoint family of omega_1-sized subsets of omega_1, of cardinality omega_2, under the two local GCH equations at aleph_0 and aleph_1. The inequality number, uniform cofinality, power-below hypothesis and actual star-omega_1-Rothberger selection property are all proved. The more general `PsiStar.problem425_of_conditions` applies under the displayed regular uncountable cardinal hypotheses. Thus the original universal implication has a counterexample under GCH; no unconditional ZFC counterexample or two-sided independence theorem is asserted.

Dependency order: GeneralizedLuzinFamily, PsiCrossingAndTopology, PsiStarRothberger, PsiCardinalInvariants, PsiProblem425. The proof constructs the generalized Luzin almost disjoint family by recursion (as in the source's construction), proves crossing of large subfamilies beyond arbitrary deleted tails, uses actual generalized Ψ topology and star selection from covers of exact size, and proves the required cardinal invariants.

Lean 4.36.0; Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Independent fresh replay of all five modules with --trust=0 -DwarningAsError=true, exit 0. Each of the five printed endpoints uses only propext, Classical.choice, Quot.sound. No extra axioms or admitted proofs.
