# Hooshmand Problem 3.22 — integer square tails

Formalization of M. H. Hooshmand, *Subindices and subfactors of infinite groups and numbers*, [arXiv:2604.08724v1, Problem 3.22](https://arxiv.org/html/2604.08724v1#S3). The endpoint `Subfactors.problem322` calculates every iterated difference set, proves exact infinite-difference length 2, and computes the entire maximal subfactor cardinality spectrum and the lower and upper subindices for every nonnegative integer tail parameter r. The spectrum is {2} for r=0 and {2r+1,2r+2} for r≥1. The source already gives the initial difference formula and the cases r=0,1; those facts are not claimed as new.

The Lean definition of subfactor uses inclusion-maximal direct sum subsets of the actual additive group, not simply a large direct packing. Upper and lower values are obtained as literal suprema and infima of the cardinal spectrum. Actual maximizing and minimizing packings are constructed.

Dependency order: SubfactorDefinitions, SquareTailDifferences, SquareTailPackings, SquareTailClassification, SquareTailProblem322.

Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All five modules passed a fresh independent strict replay with --trust=0 -DwarningAsError=true, exit 0. The endpoint uses only propext, Classical.choice, Quot.sound. No sorry or custom axiom.

## Problem 3.2 — rational periodic closed intervals

The same paper's Problem 3.2 asks for the lower and upper subindices of the union of rational closed intervals of radius 1/k around the integers, for each positive integer k. The exact endpoint `Subfactors.problem32` verifies the entire spectrum: {1} when k≤4, otherwise exactly the natural cardinalities m with m≥2, k≤4m and 2m<k. Hence the lower and upper endpoints are ceil(k/4) and floor((k−1)/2) when k≥5. Exact index stability is k≤6, which corrects the printed k=6 case of the source lemma. The argument uses the actual rational circle via fractional part and closed endpoint inequalities, and constructs equidistant packings for every attainable m.

Four added modules in dependency order after the earlier five: RationalCirclePacking, RationalCircleGaps, RationalCircleEquallySpaced, RationalIntervalProblem32. The entire nine-module package compiled in an independent fresh output directory with --trust=0 -DwarningAsError=true, exit0. P3.2 and P3.22 endpoints each depend only on the standard three axioms.
