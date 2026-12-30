# Qi, Notes on Laver Tables, Question 3: finite-quotient comparison

Source: [arXiv:2501.06733v4, Remark 4.6 and Question 3](https://arxiv.org/html/2501.06733v4#S5). Mathematical proof in the repository:
[PaperProof.md](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/problems/qi-lty-critical-cut-height/PaperProof.md).

`LTY.lean` uses the natural-number convention zero = identity. Given the finite Laver-table equations and reduction homomorphisms, it proves the row growth property, the alternating middle row, and the odd-generator top lemma (all levels, not a finite search). Given coherent injective application homomorphisms between the finite tables at a fixed critical cut, the code quotient is constructed as an actual Lean `Quotient`; the strict comparison is proved well-defined, irreflexive, transitive and trichotomous.

Endpoints:
* `Tables.odd_zero_top`: an odd right argument can return to zero only from the numerical top.
* `Yarn.greatest`: the quotient has a greatest element, including the all-zero cut and arbitrary finite initial stages before critical-point stabilization.
* `Yarn.finite_order`: if the predecessor counts stabilize at d, there is an order-preserving and order-reflecting bijection from `Fin (2^d)` to the quotient.
* `Yarn.wellFounded_iff_bounded`: the quotient is well-founded exactly when the finite predecessor counts are bounded; in the unbounded case the generators give arbitrarily late strict descents.
* `algebraic_counterexample`: explicitly constructs coherent upper-block homomorphisms, giving an unbounded-depth algebraic yarn with a greatest class and non-well-founded comparison, for any system of standard finite tables.

Scope: this formalizes the finite-table and direct-limit order part of the paper proof. It still takes the standard Laver-table existence/finite-quotient representation, the eventual critical-point/oddness identification, and the existence of an actual I2 embedding sequence with an unbounded cut (Qi Proposition 4.8 and its critical-sequence calculation) as mathematical inputs, not Lean theorems. The explicit upper-block algebraic yarn is not claimed to be realized by rank-to-rank embeddings. Thus the complete set-theoretic original Q3 is not yet an unconditional Lean endpoint.

Verification with Lean 4.36.0 and Std only:

```sh
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o LTY.olean LTY.lean
LEAN_PATH=. leanchecker --fresh LTY
```

All six audited endpoints depend only on `propext`, `Classical.choice`, and `Quot.sound`. No custom axioms or sorry.
