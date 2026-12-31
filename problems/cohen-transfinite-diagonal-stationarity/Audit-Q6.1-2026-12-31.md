# Benhamou–Zhang Q6.1 diagonal-stationarity audit (2026-12-31)

## Scope

The candidate proves an exact possibility-set criterion for Cohen forcing and
the published diagonal-stationarity notion at all ordinal ranks up to the
ambient regular cardinal. It gives the literal weak-inaccessible separation
by adding Cohen reals. It explicitly does **not** solve the intended
strongly-inaccessible separation or the ordinary (non-diagonal) stationarity
branch of the source question.

## Source-level checks

* The published definition (with d-stationary premises) and the positive-limit
  reflection convention are used, avoiding the preprint's omitted d.
* The criterion is proved by induction on the rank: rank 0 is boundedness,
  rank 1 uses the ground-club subclub lemma for ccc forcing, and higher ranks
  use lower-rank preservation plus the normal ideal's closure under clubs.
* The sufficiency proof handles arbitrary names by countable antichains and
  a ground support of size at most the regular ambient cardinal. Its closure
  club bounds both supports and possible rank values, including the n=alpha
  case.
* A single diagonal sequence of possibility sets is indexed below the
  eventual reflection point. The index-0 rank-1 test forces that point to be
  regular, allowing the lower-rank criterion to be applied in the local
  Cohen factor.
* The final factorization explicitly re-applies the induction to the
  remaining tail; it does not assume that a complete subforcing alone
  preserves higher-rank stationarity.

No source-level contradiction was found in this scoped Cohen-preservation
argument.

## Remaining boundary

The theorem does not give a strongly inaccessible non-Pi-1-1-indescribable
example, nor does it settle the ordinary stationarity alternative. It has no
Lean formalization or fresh executable replay. Keep it classified as a
literal diagonal weak-inaccessible answer and a preservation theorem, not as
a full resolution of Benhamou–Zhang Q6.1.