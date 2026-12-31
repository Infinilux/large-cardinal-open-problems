# Chan–Jackson–Trang Q8.1(ii) audit (2026-12-31)

## Scope

The candidate gives a relative-consistency negative answer to Q8.1(ii): under omega-squared Woodin cardinals, an AD+ model with a unique fine normal measure on P_(omega_1)(R) has a constant-factor transitive ZF-minus ultraproduct for which Los's theorem fails. It does not address Q8.1(i) or Q8.1(iii).

## Source-level checks

* The Los-to-uniformization lemma uses only fineness and countable completeness. Local choice functions on each countable sigma are individually coded by reals and decoded inside the transitive ZF-minus factor; no simultaneous choice of all local functions is assumed.
* The relation y notin OD_x is total in the AD+ model because OD_x reals are well-orderable while AD rules out a well-order of all reals. Any uniformizing function is ordinal-definable from some real, so evaluation at that real gives the contradiction.
* The set-factor construction L_gamma(B) is performed in an outer ZFC universe and then transferred by absoluteness to the transitive AD+ inner model. The audit checked finite-formula reflection, Collection and the absence of an illicit Power Set claim.
* The failure is not attributed to ill-foundedness: DC plus countable completeness supports the stated well-foundedness argument.

No source-level contradiction was found in this scoped counterexample.

## Remaining boundary

The separate Q8.1(i) and Q8.1(iii) questions remain open in this work. There is no Lean formalization or fresh executable replay; the result is a candidate relative-consistency proof, not peer-reviewed.