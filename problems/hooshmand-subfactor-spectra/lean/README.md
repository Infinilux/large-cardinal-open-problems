# Hooshmand Problem 3.22 — integer square tails

Formalization of M. H. Hooshmand, *Subindices and subfactors of infinite groups and numbers*, [arXiv:2604.08724v1, Problem 3.22](https://arxiv.org/html/2604.08724v1#S3). The endpoint `Subfactors.problem322` calculates every iterated difference set, proves exact infinite-difference length 2, and computes the entire maximal subfactor cardinality spectrum and the lower and upper subindices for every nonnegative integer tail parameter r. The spectrum is {2} for r=0 and {2r+1,2r+2} for r≥1. The source already gives the initial difference formula and the cases r=0,1; those facts are not claimed as new.

The Lean definition of subfactor uses inclusion-maximal direct sum subsets of the actual additive group, not simply a large direct packing. Upper and lower values are obtained as literal suprema and infima of the cardinal spectrum. Actual maximizing and minimizing packings are constructed.

Dependency order: SubfactorDefinitions, SquareTailDifferences, SquareTailPackings, SquareTailClassification, SquareTailProblem322.

Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All five modules passed a fresh independent strict replay with --trust=0 -DwarningAsError=true, exit 0. The endpoint uses only propext, Classical.choice, Quot.sound. No sorry or custom axiom.
