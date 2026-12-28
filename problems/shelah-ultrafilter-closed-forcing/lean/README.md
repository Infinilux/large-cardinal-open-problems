# Shelah ultrafilter forcing: Question 73

Source: Emmanuel Balderas, David Chodounský and Osvaldo Guzmán,
[*Shelah ultrafilters*, arXiv:2512.08081v1](https://arxiv.org/abs/2512.08081),
[Definition 11, PDF p. 5](https://arxiv.org/pdf/2512.08081v1#page=5)
and [Question 73, PDF p. 19](https://arxiv.org/pdf/2512.08081v1#page=19).
The question asks whether the forcing of filters on the natural numbers
whose dual ideals are isomorphic to countable iterated-Fin powers is
sigma-closed.

**Answer:** yes. The Lean endpoint is
`ShelahFilters.question73_source` in `ShelahQuestion73Source.lean`.
For an arbitrary increasing sequence of actual Mathlib filters of the
specified type, it produces an actual proper filter containing every
member of every filter in the sequence, itself of the same type.
This is the nontrivial forcing-strengthening interpretation of closure.
The same file also proves `question73_literal_inclusion` for the
alternative literal-inclusion order convention: the cofinite filter is
already a lower bound. These are both interpretations of Q73, not two
separately counted open questions.

## Actual definitions and proof dependencies

1. `FinPowers.lean` builds carriers and ideals by ordinal recursion:
   the singleton carrier at zero, Fubini sum over the natural numbers
   at successors, and the Fubini sum over **all** smaller ordinals with
   the bounded ideal at a limit. The rank-one carrier, a sigma of
   singletons, is isomorphic to the natural numbers and has precisely
   the finite-set ideal. The limit index type is Mathlib's
   `Ordinal.ToType`, a small copy of every predecessor of the ordinal.
   Ideal laws, countability, and density of powers greater than one are
   proved.
2. `FinPowerKatetov.lean` proves the needed bijective Katětov witnesses.
   The relevant classical input is the property Kat of iterated Fin,
   Barbarski–Filipów–Mrożek–Szuca (2013), *When does the Katětov order
   imply that one ideal extends the other?*, Colloq. Math. 130,
   91–102, Example 4.1 (the source's Theorem 12).
   Here their needed property is proved directly: the actual iterated
   powers absorb countable fibers on a co-small domain. A small
   infinite reserve in a dense target permits completing the resulting
   injection to an entire-base bijection. No cited Katětov theorem is
   assumed as a hypothesis or axiom. The monotone Katětov maps between
   all powers are constructed via projections and ordinal induction.
3. `FinPowerPositive.lean` proves that any positive subset of a
   nonzero countable power contains an injective, preimage-preserving
   copy of a possibly higher countable power. Successor and limit
   rows use genuine distinct cofinal indices and a common ordinal
   bound on the child-witness ranks.
4. `ShelahClosed.lean` amalgamates the sequence of literal power copies.
   For a strictly increasing chain, the disjoint positive differences
   supply rows of a single larger successor power. The unused row
   supplies a reserve that extends the injection to a bijection with
   all of ℕ. Non-strict chains are handled by an eventual constant
   condition or a cofinal strict subsequence.
5. `ShelahQuestion73Source.lean` proves equivalence with the source's
   image-based ideal isomorphism definition, properness of the filter,
   and both order conventions using actual Mathlib `Filter ℕ`.

This proves the complete Q73 only. It does not assert forcing
equivalence of the two forcings or answer Questions 70–72.

## Reproduction

Lean **4.36.0**, Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
With the exact Mathlib checkout, cached dependencies, and independent
Lean export/Nanoda tools available:

```sh
cd /path/to/mathlib
SRC=/absolute/path/to/problems/shelah-ultrafilter-closed-forcing/lean
OUT=$(mktemp -d)
export LEAN_PATH="$OUT:$(pwd)/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
for m in FinPowers FinPowerKatetov FinPowerPositive ShelahClosed ShelahQuestion73Source; do
  lean --trust=0 -DwarningAsError=true -R "$SRC" -o "$OUT/$m.olean" "$SRC/$m.lean"
done
leanexport ShelahQuestion73Source -- ShelahFilters.question73_source ShelahFilters.question73_literal_inclusion > "$OUT/theorem.ndjson"
```

The permitted foundational axioms are `propext`,
`Classical.choice` and `Quot.sound`, appropriate for the source's ZFC
proof. There are no custom axioms, admitted results, or assumed
positive-set or chain-closure principles.

**Verification:** all five modules rebuilt from an empty output
folder with `--trust=0 -DwarningAsError=true`. Both endpoints use
only the three standard axioms. The independent Nanoda kernel checked
8,912 transitive declarations of their combined export with zero errors.
