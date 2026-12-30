# The missing 3-star factorization of the countable complete graph

Lean formalization of the existing candidate paper proof in `paper/ThreeStarFactorization.md`, resolving the specific k=3 factorization question explicitly left open after Proposition 4.5 of Costa–Traetta, *Factorizing the Rado graph and infinite complete graphs*, Ars Mathematica Contemporanea **24** (2024), #P1.02, [DOI 10.26493/1855-3974.2616.4a9](https://doi.org/10.26493/1855-3974.2616.4a9), [arXiv:2103.11992, §4, p.13](https://arxiv.org/pdf/2103.11992#page=13). Their Propositions 4.1, 4.4 and 4.5 settled all positive integers k other than 3. Their Proposition 4.6 rules out a particular cyclic-translation construction in this remaining case, not the existence of a factorization itself.

The exact endpoint is `ThreeStarFactorization.original_S3_factorization`, in `StarIso.lean`. It constructs a countable sequence `F : ℕ → SimpleGraph ℕ` of actual spanning factors such that every factor is isomorphic (via a native graph isomorphism) to `S3`, the disjoint union of three standard countably infinite stars, and every pair of different natural numbers is adjacent in exactly one factor. Thus every edge of the complete countable graph belongs to exactly one of the factors, and every vertex is covered in each factor. No assumption of the existence of a suitable tree, matching, or infinite shifts is used as an axiom.

## Modules

1. `StarTree.lean` constructs the actual incidence tree from finite lists of tokens and row labels, with three point vertices per row, distinct labelled child rows for each colour and multiplicity parameter at each point, unique lower neighbours, connectedness and acyclicity. Acyclicity is proved by choosing a vertex of maximal depth on a hypothetical cycle and rotating the cycle to that vertex.
2. `StarRoutes.lean` proves unique directions toward any different vertex using native shortest paths in the tree. It proves the distance expansion law and that two away endpoints of different rows form a long pair, whose first and last rows are exactly those rows. Each away-endpoint set has cardinality two.
3. `StarLong.lean` proves the actual bijection `A0equiv` between valid row-point demands and all long unordered edges, using the four-demand matching table on every pair of rows. The two directions of every long edge are distinguished by a Boolean-coordinate equation; the converse routing lemma recovers the row pair from every long edge. Native `Sym2` represents unordered pairs.
4. `StarMultiplicity.lean` proves that `A0` gives infinitely many leaves to every centre of every row, and proves that a chosen centre moves strictly farther from its fixed exterior point.
5. `StarShift.lean` uses distinct numerical colours for the short edges and constructs an infinite chain of demands for each one. The rows are proved pairwise distinct within and across all chains. Shifting each chain by one puts its initial short edge into the matching while preserving all old long edges and the infinite supply of leaves at each centre. `A1_injective`, `A1_surjective` are the exact global matching results.
6. `StarFinal.lean` turns the matching into native `SimpleGraph` factors on ℕ and establishes the infinite-star incidence properties and the unique factor for every unordered distinct pair. This proves `three_star_factorization`.
7. `StarIso.lean` defines the standard S3 graph on `Fin 3 × Option ℕ` and constructs an actual graph isomorphism from it to each factor. `original_S3_factorization` is the literal source-question endpoint.

Scope: the original missing case k=3 is answered; no claim is made to classify general graphs of finite domination number or to reprove the authors' other cases.

## Reproduction

Lean 4.36.0; Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With the dependencies available, `lake build` builds the package. The recorded strict replay compiled the seven modules in the listed dependency order in a fresh output directory using `--trust=0 -DwarningAsError=true -t 0`. The final theorem and all printed lemmas rely only on `propext`, `Classical.choice`, and `Quot.sound`.
