# Lean checks for nine preprint arguments

[Nine draft preprints, individual PDFs and XeLaTeX sources](preprints/README.md) · [Collected PDF](preprints/Nine-Preprints.pdf)

This package checks the new deductions in the linked manuscripts. It uses Lean 4.36.0 and Std. The statements are about specific mathematical constructions, with background results expressed as parameters. A kernel check of a conditional result establishes the implication. The interpretation of its parameters in a model of set theory remains a mathematical obligation.

## Reproduce

From this directory run the following commands with the pinned Lean distribution.

~~~sh
lake build
lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false Audit.lean
lake env leanchecker --fresh -v Cores
~~~

[Audit.lean](Audit.lean) lists the entry points and intermediate lemmas with their axiom audits. The last command replays the dependency closure in a fresh environment. The Lean declarations carry their mathematical hypotheses in their types, so `#print axioms` alone cannot audit the scope of a theorem.

## Scope by manuscript

| Item | Result checked | Input boundary |
| --- | --- | --- |
| 4 · [DKO Q4.4](../../problems/dko-q44-rank-berkeley-strength/PaperProof.md) | [DKO.corrected](Cores/DKO.lean) constructs the failure recursion, verifies agreement and the ordinal contradiction, and connects chain compactness, ordinary compactness and weak extendibility at existential infinite indices. | Rank facts, diagrams, ordinal comparison and transfer of full satisfaction. The marked ordinal can exceed the critical point. Only the revised theorem in §§1–3 is used. |
| 5 · [Garti–Hayut Q3.4](../../problems/magidor-i0-nonlimit/PaperProof.md) | [Magidor.common_condition](Cores/Magidor.lean) proves the cofinal-endpoint contradiction, union and simultaneous master construction, image-filter inclusion, capture of new subsets, and the coloring obstruction. | Stage data include support, cover, name bounds, density, directed image families and mixing. Extension data include distributivity, the lifting criterion, coherence/club facts and the Magidor obstruction. |
| 6 · [Tsaprounis Q6.6](../../problems/super-n-huge-global-gch-preservation/UltrahugePreservation.md) | [Ultrahuge.preserve](Cores/Grouping.lean) groups dense sets, constructs a generic through a master, and applies [mixed-seed recovery](Cores/Ultrahuge.lean) for a fixed requested degree, obtaining rank inclusion and sequence closure in one target. | The adjusted prefix, master, internal enumeration, two closure bounds, set lift, elementary trace, collapse and factor data are inputs. For the separate [super n-huge question](../../problems/super-n-huge-global-gch-preservation/PaperProof.md), [SuperHuge.preserve](Cores/SuperHuge.lean) checks the last interval and the original critical degree as described below. |
| 7 · [Cano–Di Prisco–Hrušák](../../research-audits/CanoDiPriscoHrusakSemiselectiveZFCCounterexample.md) | [Cano.Stationary.coideal](Cores/Decoration.lean) constructs the labelled club tree and its thinning, proves fusion and applies [the dense-set diagonal and P-point contradiction](Cores/Cano.lean). | Ordinary ω₁ data and a stationary co-stationary subset in closure-point form. The tree and fusion are proved. The properness and publication-history discussion is outside the theorem. |
| 8 · [GL](../../research-audits/TenCateKuijerWolterGLUniformSize.md) and [Grz](../../research-audits/TenCateKuijerWolterGrzUniformSize.md) | [Modal.gl_grz](Cores/ModalBounds.lean) verifies both bounds for each budget m ≥ 12, from 2^⌊(m−12)/60⌋ − 1 to 2^(20m+60), counting distinct subformulas. [Modal.tight](Cores/Lower.lean) gives the linear-size hard family. | No problem-specific assumptions. Finite strict transitive frames and finite reflexive partial orders are the semantics. The bridge to Hilbert systems is the usual finite-frame completeness theorem. Exact signature and consequences with fresh atoms are included. |
| 9 · [Hamkins Q10](../../problems/hamkins-laver-nonmeasurable-domain/PaperProof.md) | [Laver.canonical](Cores/Laver.lean) proves the prescribed-domain obstruction by injecting subsets into concentrating measures and identifying Mitchell rank zero. | Normal-measure tests, factor maps and Łoś, the exhaustive coherent sequence and Habič's unrestricted positive result are inputs. Only the measurable question is addressed. |
| 10 · [Brendle–Hrušák–Parente Q3.16](../../problems/random-algebra-almost-refinement/PaperProof.md) | [RandomPart.reverse](Cores/Tukey.lean) proves the new reduction for almost refinement via admissible slalom edges, stabilization and the common [partition fold](Cores/Random.lean). The equivalence and both invariant transfers follow. The [reduced power](Cores/ReducedPower.lean) is treated below. | Borel probability facts, geometric Borel–Cantelli, dense labels, the localization comparison and the published lower map. No CH premise. |
| 11 · [Cai–Tsaprounis Q3.17, global](../../problems/cn-global-superstrong-gch-preservation/PaperProof.md) and [ultrastrong](../../problems/cn-global-superstrong-gch-preservation/UltrastrongPreservation.md) | [Correct.global](Cores/Correct.lean) and [FiniteLift.ultrastrong](Cores/FiniteLift.lean) prove correctness by reflection to a fixed set forcing and handle the finite critical orbit and rank-extender recovery. | Syntax and ground complexity, rank names, truth, homogeneity, Friedman's lift and the respective quotient and collapse facts. The ultrastrong argument does not require the first image to exceed the requested length. |
| 12 · [Dimopoulos Q5.4](../../problems/woodin-limit-strong-compactness-identity-crisis/PaperProof.md) | [WSC.reduction](Cores/Crisis.lean) combines local prediction, singular prefix coding, two Woodin preservation arguments, isolated lifts, nonreflection and descent at a common critical point. | GCH is retained. The iteration and embedding data, arithmetic outside the two singular checks, coding, lifting and gap theorems are explicit hypotheses. The endpoint is Theorem 4.2. The [printed question](https://arxiv.org/pdf/1710.05743v4#page=19) refers to 4.1. |

## Reading the formalizations

The smallest self-contained entry point is [Modal.gl_grz](Cores/ModalBounds.lean). For the forcing arguments start with each top-level theorem and expand the structures used in its hypotheses. In particular, [the inner recursion](Cores/Grouping.lean) needs only internal closure for a single group. The [outer recursion](Cores/Diagonal.lean) uses bounds for proper initial segments. In [WSC.descend](Cores/Descent.lean) the strong and strongly compact witnesses have the same critical point, but can be different embeddings. The approximation/cover version uses the gap parameter ω₁ after a closure point at ω, following [Hamkins, Theorems 3 and 31](https://arxiv.org/pdf/math/0307229).

The Lean metatheory uses classical reasoning. In particular the DKO proof chooses unique ordinal bounds and never selects a simultaneous family of models. An object-language derivation from ZF, verification of the cited literature, peer review and claims of priority are separate issues.


### The coideal construction

[Branches](Cores/Branches.lean) codes a partition requirement on each ray and constructs the thinning. [ClubTree](Cores/ClubTree.lean) uses a variant of the manuscript's labelling. A real at a successor chooses both its label and a sufficiently large point of S, so no separate bijection of the successor set is needed. A nonzero limit has at most one continuation. [ClubFacts](Cores/ClubFacts.lean) replaces the countable elementary submodel by the closure of all finite plays of fixed response functions. The function assigning an upper bound to each such play is fixed before choosing the point of S. [Decoration](Cores/Decoration.lean) builds the infinite sets by well-founded recursion with an actual countable pseudointersection at limits.

### Splitting and reaping of the reduced random algebra

This is a consequence of item 10. [RandomPart.Coin.reduced_power](Cores/ReducedPower.lean) computes both invariants in the form of equivalences for indexed families. For every index type I the quotient has a splitting family indexed by I iff either the classical relation or null inclusion has an unbounded family indexed by I. For every I mapping onto its square, the quotient has an I-indexed reaping family iff both relations have I-indexed dominating families. Taking least sizes gives min(s, add(N)) and max(r, cof(N)), respectively, by the usual arithmetic of infinite cardinals.

* [Oscillation](Cores/Oscillation.lean) constructs nested open sets and the alternating Borel set on bit strings. At stage n use one open cover per possible cylinder length k with absolute error at most 2^(-n-k-4). The least admissible length is locally constant on that cylinder. The proof works at every point of an arbitrary null set.
* [Flips](Cores/Flips.lean) constructs saturation under finite bit changes and the Borel density-one points. Their saturation has null complement for each positive element. The complement witnesses null inclusion if the positive element decides the oscillating set.
* [Reaping](Cores/Reaping.lean) transfers both lower maps to sequences. The chosen right map takes a countable union over the positive coordinates. The proof descends the reaping relation to the quotient by eventual almost-everywhere equality on Borel representatives and proves equivalence with the representative presentation.
* [Stripes](Cores/Stripes.lean) verifies the coin-space case of [Brendle, Hrušák and Parente, Proposition 4.3 and Theorem 4.4](https://arxiv.org/pdf/2410.18595v2#page=8) together with Reaping. The n-th output uses a positive intersection of a cell with the cylinder of the first 1 at n. [ReducedPower](Cores/ReducedPower.lean) proves the two inferences for sequential composition and applies the upper and lower maps.

In addition to the probability and approximation facts for item 10, the inputs are outer regularity for null sets, countable unions of null sets, single-bit invariance of Borelness and nullity, the zero-one and dyadic density theorems and the cylinder mass bound. See [Regular](Cores/Oscillation.lean) and [Laws](Cores/Flips.lean). Only the direction from localization to null inclusion is used for these two formulas. All classical subsets of the naturals are used as representatives modulo finite sets.

### Q6.6, second question

[SuperHuge](Cores/SuperHuge.lean) checks the new steps in §§4–5 for every finite n ≥ 1, including n = 1 with no intermediate homogeneity step. The normalized ultrapower, earlier set lifts and nice-name bounds are background. Distinct dense requirements have distinct old representative functions. Ground pairing codes them into old subsets of θ. The previously verified Cohen blocks therefore suffice to diagonalize over all requirements below a master in the last target interval. Only the ambient enumeration is bounded by θ⁺.

The prefix lift, derivation of the normal fine measure, ordinary ultrapower and its closure at the original θ are inputs. The proof recovers the ordinal images using clipped order types of initial sections of the image seed. Comparing the two orders of bounded representatives gives equality at each step. Thus the original θ is exactly the new n-th iterate and the new first image still exceeds the requested bound. The C⁽ᵐ⁾-ultrahuge supplement is separate.
