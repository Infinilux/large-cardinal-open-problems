# Friedman–Gitman–Müller, Question 2 · Lean 4

[Paper argument, §§2–4](../paper/StableCoreNonIdempotence.md) · [Published §3, Theorem 3.1 and §8, Question 2](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/structural-properties-of-the-stable-core/17A9FAE3026C1457C77E679E17B16E4F) · [Lean source](StableCore.lean)

Can the stable core of the stable core be strictly smaller? In the two forcing extensions of the paper, `question2` derives

$$\mathrm{SC}(U)=W=L[r],\qquad \mathrm{SC}(\mathrm{SC}(U))=L\subsetneq W.$$

The same operation is applied twice to underlying universes. The second application recomputes the predicate. The separating set is the Cohen real $r$.

## Deductions checked

* `mapsMixer` constructs involutions of partial maps by swapping values on the overlap and taking a common extension. This equivalent proof of weak homogeneity works for finite Cohen conditions and the small-domain collapses. `fullMixer` and `codingMixer` assemble the involutions and common extensions coordinatewise for the full-support product of trivial and collapse factors.
* `no_conflict` and `old_code` identify each bit of an ordinal-definable code with the existence of a ground condition forcing that bit. `hod_sub_ground` recovers the coded set in the ground. Separation uses the poset as a ground parameter. Its ordinal definability in the ground is unnecessary.
* `dense_opposes` and `real_new` separate the Cohen real from every ground real. `first_core` uses homogeneity to compute the first extension's core. `second_core` combines the recovered real with constructibility absoluteness for the lower inclusion and the coding product's homogeneity for the upper inclusion.

## Boundary

`Extension` supplies the ordinary forcing theorem, invariance, ground Separation, ordinal coding of HOD sets and absoluteness of rooted collapse. Forcing constructions and automorphisms are interpreted in the respective grounds. `Operations` and `First` use the standard inner-model inclusions, the genericity of the Cohen real and minimality of $L$ and $L[r]$. `Second` uses the concrete product and recovery in **one** slice from the published Theorem 3.1. Neither equality of cores nor non-idempotence is supplied as input.

This checks the argument over the cited forcing and inner-model facts. It leaves construction of the generic extensions and the original coding theorem to the references. Question 3 and arbitrary finite iterations are outside this check.

## Reproduce in this directory

~~~sh
lake build
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true StableCore.lean
lake env leanchecker --fresh -v StableCore
~~~

Lean 4.36.0 and Std only. The source prints axiom dependencies.
