# Gilton Q6.2 progressive-spectrum audit (2026-12-31)

## Status

Gilton's Question 6.2 asks for the progressive-set version of the Tukey
spectrum problem. The repository's `ProgressiveStrongSpectrum.md` is a
supplement to Q6.4, not an answer to Q6.2. It constructs a countable
progressive set `A) and a regular `lambda>sup(A)) with
`lambda in pcf(A) but `lambda notin spec^*(A)). Since `lambda) remains
in ordinary PCF, this does not decide the progressive Q6.2 separation that
requires the relevant PCF/spec distinction.

## Source-level checks

* The Prikry scale construction uses a Laver-prepared supercompact `kappa),
  `C={kappa^{+n}:1<=n<omega}), and `mu=kappa^{+omega}). The two forcing
  steps preserve the regular tail cardinals and add no bounded subsets of
  `kappa).
* The pointwise cofinality argument for `(prod C)^V) is used only to obtain
  fewer than `lambda) ground bounds on the `C)-coordinates. The support
  floor and regularity of each member of `C) are explicitly used.
* The Prikry sequence yields a countable cofinal set `B) of regular
  cardinals below `kappa), and Tsukuura's scale argument is invoked to
  obtain `lambda in pcf(B)`. Adding `C) gives progressive `A=B union C)
  with `lambda>sup(A)).
* The common-bound argument then proves `lambda notin spec^*(A)), but does
  not show `lambda notin pcf(A)`; indeed the construction intentionally
  proves the opposite.

No source-level contradiction was found in the stated Q6.4 construction.
The conclusion in the file that Q6.2 remains open is therefore correctly
scoped and should not be upgraded to a solution.

## Verification boundary

This is a source-level audit only. The directory has no Lean formalization,
and no fresh executable replay was claimed. The large-cardinal, Prikry-scale,
and PCF inputs remain external assumptions/results. The unresolved target is
the actual progressive Q6.2 question, not the already-established Q6.4
counterexample.
