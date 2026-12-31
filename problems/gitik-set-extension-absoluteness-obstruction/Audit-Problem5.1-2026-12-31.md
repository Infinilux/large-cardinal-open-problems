# Ikegami–Schlicht Problem 5.1 supplementary-question audit (2026-12-31)

## Scope

The candidate addresses the explicit supplementary question after Problem 5.1:
whether the Cohen-product and random-algebra absoluteness failures persist
after **arbitrary set forcing**, including non-wellorderable forcing in the
Gitik symmetric model. It does not settle the main absolute-consistency
question or the Hechler version.

## Source-level checks

* The argument keeps the external enumeration of a hereditarily symmetric
  forcing name in the original ZFC ground. It does not assume that the
  symmetric model can well-order the forcing or its evaluated conditions.
* Every individual atomic decision is reduced to a finite closed support via
  the source's finite-support truth lemma. The auxiliary ZFC model jointly
  captures the bounded block and the finite restrictions needed for all name
  supports.
* The decision table is formed internally in the symmetric model using its
  forcing relation and Separation. Its external code only indexes the
  ground enumeration of subnames, so no hidden maximal-antichain choice is
  used.
* Distinct rows of the table yield an injection from the successor initial
  ordinal into a power set whose size is bounded below an inaccessible
  `chi), giving the Hartogs contradiction. The later strong-limit argument
  then transfers the Cohen/random-algebra failure using the source's
  niceness assumptions.

No source-level contradiction was found under the Gitik-model and
finite-support hypotheses.

## Remaining boundary

The proof is a candidate, not Lean-verified or externally peer-reviewed. It
does not settle the main Problem 5.1 consistency question, the Hechler
iteration, or alternative almost-huge constructions. The arbitrary-poset
Hartogs-bound result should remain labeled as a scoped supplementary answer.
