# Chan–Jackson–Trang Question 8.1(ii)

[Question 8.1(ii), p. 27](https://williamchan-math.github.io/papers/infty_borel_codes_natural_models.pdf#page=27) · [Paper argument](../PaperProof.md) · [Lean proof](LosFailure.lean)

`CJT.q81ii` shows that two instances of Łoś's theorem cannot both hold in the proposed example. The first transfers an existential formula. The second transfers its matrix at the purported witness. The factors are copies of one transitive set model. This is a conditional check of the deduction in §§1–2 and §4 of the manuscript.

* Use binary reals, as subsets of ℕ. The relation at x asks for a real outside OD from x. Each countable domain has a local choice function in the factor. No family of those local choices is selected.
* For a single representative F and a real x, define y(n) by the measure-one test on the event that the n-th bit of F(σ)(x) is set. `digit` proves agreement on a measure-one set. `uniformizes` intersects those sets with the cone at x and the set where F is a correct local choice function. Thus y is outside OD from x.
* `one_parameter` inducts on construction stages and combines finitely many real parameters by pairing. Apply it to the object coding F. For a suitable x the digit events are definable from x, so the unique ordinal-definable measure makes y ordinal definable from x. `obstruction` gives the contradiction.
* `q81ii` uses one quotient representative. The type `Q` and the relation `rep` restrict the statement to the internal ultraproduct. No choice of a representative for each quotient class is assumed.

Inputs include the derived-model and uniqueness results in [Trang, Theorems 1.1–1.2 and Lemmas 2.2, 2.4](https://sites.cos.unt.edu/~ntrang/StructureLRmu.pdf#page=2), the transitive ZF⁻ factor and its decoding of individual countable graphs, the determinacy consequence for OD reals, the fine measure's intersection and bit-decision facts, and closure of definitions under substitution. The consistency construction from ω² Woodin cardinals and the verification of the factor's ZF⁻ schemes remain paper arguments. The proof concerns only part (ii).

Run in this directory with Lean 4.36.0 and Std.

~~~sh
lake build LosFailure
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true LosFailure.lean
lake env leanchecker --fresh -v LosFailure
~~~
