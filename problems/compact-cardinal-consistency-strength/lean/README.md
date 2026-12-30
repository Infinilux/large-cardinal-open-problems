# Feller–Holy Question 29 · first and fourth bullets

[Original questions, p. 18](https://arxiv.org/pdf/2608.20883v1#page=18) · [Selector argument](../paper/LeastLocalCompactCofinality.md) · [Consistency lower bound](../paper/InaccessibleInL.md)

Both statements are conditional deductions. The paper proofs interpret the background data. The local property has the vocabulary size bound from [Definition 1](https://arxiv.org/pdf/2608.20883v1#page=1). In `LocalCompactness.Compact`, only the subtheories tested in `Local` have a size restriction. The full theory may use arbitrarily many sentences in the permitted language.

## Q29(1)

[Selector.lean](Selector.lean) proves `LocalCompactness.q29_first`, the failure of compactness at Mathlib's ℵ_{ω₁}. It assumes ordinary syntax and satisfaction for implication, negation and countable conjunctions, disjoint language expansions with reducts, and the lower bound from Feller–Holy's Theorem 2.

* Each real is tested by a countable conjunction of signed atoms. The implications controlled by that test impose the corresponding countertheory. Every candidate model realizes its own test, so it would have to model an impossible theory.
* For a small fragment choose a larger threshold, then one real coding that threshold. Injectivity of the syntactic implication bounds the active fragment by the original fragment size. Expand a model of these consequents on the same domain.
* The proof takes the union of the disjoint vocabularies only over ω₁, even if the number of reals is much greater. It derives the size bound, the surjection from binary sequences and the cofinal thresholds ℵ_{α+1} for α < ω₁. Neither CH nor a bound on the number of sentences is needed.

## Q29(4)

[FellerHoly.lean](FellerHoly.lean) proves `LocalCompactness.q29_fourth`. It stops at the lower bound needed for this question. The displayed conclusion gives an uncountable regular cardinal c ≤ κ for which no ambient function maps the constructible subsets of any α < c onto c. This implies strong inaccessibility in L. The stronger weak-compactness supplement and the formal arithmetization of consistency are outside the check.

* `LocalPower` records the external countable intersection property of the measuring filter from [Definition 8 and Proposition 10](https://arxiv.org/pdf/2608.20883v1#page=4) and the membership test for representatives. `genuine` derives external well-foundedness by turning any descending sequence into one at a single point. No closure of the small model under countable sequences enters.
* `Preparation` and `Lift` express the small-model and forcing-free ultrapower background. After well-foundedness, the transitive collapse supplies the image-order facts, the seed bound, elementarity on cofinal and surjective witnesses, and the level and condensation facts for L. The existence of this data from the original compactness hypothesis is a paper input.
* `moved` and `critical` use the order type of the seed to produce a least moved ordinal b above ω. `regular` rules out b.cof.ord < b by applying the lifted cofinal map at b. Thus b is itself the initial ordinal of its cofinality, an uncountable regular cardinal. This also handles countable ordinals without a separate fiber calculation.
* `strong` identifies the constructible subsets at the source level, checks that every relevant target subset is fixed, then applies the lifted surjection to the missing point b. Constructibility is represented by the class predicate L and its level data.

## Check

Use Lean and Mathlib v4.36.0. [Audit.lean](Audit.lean) prints the definitions, endpoints and axiom dependencies.

~~~sh
lake exe cache get Mathlib.SetTheory.Cardinal.Regular Mathlib.SetTheory.Cardinal.Arithmetic Mathlib.Order.WellFounded
lake build FellerHoly
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env leanchecker --fresh -v FellerHoly
~~~
