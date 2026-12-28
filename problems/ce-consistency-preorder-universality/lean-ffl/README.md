# Membership and nonmembership consistency orders over PA

This standalone Lean project formalizes Questions 9 and 13 of
[Hamkins–Stonestrom](https://arxiv.org/html/2610.24919v1#S5).
Its endpoints are `question9` and `question13` in
[`HamkinsStonestrom.lean`](HamkinsStonestrom.lean). Both use the same underlying
theorem, `ce_preorder_universality`, with different polarities.
The conclusions are external theorems about the proofs of first-order Peano
arithmetic, **not** a single assertion that PA proves a universal
identification of the input preorder with its consistency order.

For every computably enumerable preorder P on the standard natural numbers,
there is a single parameter-free Σ₁ membership formula A(x) for which

* m P n iff PA proves Con(PA + A(n)) → Con(PA + A(m));
* with a possibly different formula B(x), m P n iff PA proves
  Con(PA + ¬B(n)) → Con(PA + ¬B(m)).

The theorem also proves that the standard extension of each chosen formula is
c.e. The presentation matters, not just which naturals belong to that
extension. The proof works in Lean's metatheory with the standard model of PA;
it does not assume that PA decides the c.e. input, an effective
inseparability oracle, or the desired representation.

## Direct proof used by the Lean implementation

1. Express the input relation as the existence of a natural-number witness
   for a bounded arithmetical formula (`FreezeRepresentation.lean`).
2. A self-referential Σ₁ test searches for a standard PA proof of a
   comparison together with a finite binary coloring that contradicts it but
   respects every input edge observed by that stage. The first stage and
   first eligible coloring determine a single membership presentation at all
   numerals (`FreezeCode.lean`, `FreezeMatrix.lean`, `FreezeEvent.lean`).
3. A first standard event would make PA prove the source axiom and refute
   the target axiom of the very comparison it found. This is incompatible
   with a PA proof of that comparison. Thus in any PA model, any event must
   occur beyond all standard stages (`FreezeModel.lean`, `FreezeOrder.lean`).
4. Each true edge has a standard witness seen before any such event. Hence
   PA proves the required implication. For a false edge i not-P j and any
   proposed comparison proof, a sufficiently large standard stage has a
   certificate: among its finitely many entries, color exactly k for which
   i not-P k. Transitivity makes this a downward-closed coloring, and it
   separates j from i. This would be a forbidden standard event, proving no
   such proof exists (`FreezeColor.lean`, `FreezeRealization.lean`).

The older pointwise FGH comparison remains in `PAConsistencyComparison.lean`.
It is not used as a substitute for the single effective presentation above.
The new route does not require all of the paper's auxiliary theorems, or an
implementation of effective inseparability.

## Reproduction

Lean 4.36.0; pinned
[Foundation](https://github.com/FormalizedFormalLogic/Foundation/tree/74a3056a1ec1bb40d93adc8c238aed5bfbf18895),
using mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true --trust=0 HamkinsStonestrom.lean
```

The four final `#print axioms` commands should list only the standard Lean
axioms `propext`, `Classical.choice`, and `Quot.sound`. Matching the paper's
wording and attribution is a separate review from the kernel check.
