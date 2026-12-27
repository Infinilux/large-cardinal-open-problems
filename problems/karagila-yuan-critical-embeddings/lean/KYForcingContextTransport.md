# Exact elementary transport of the symmetric forcing relation

`KYForcingContextTransport.lean` connects the canonical ground forcing
definition to `KYElementaryLift.LiftData`. A presentation packages an
actual ground, an injective condition encoding, and the exact poset,
support and action parameters of `KYGroundForcingDefinability`.

* Ground elementarity and transport of the poset condition code give the
  actual decoded image of every source condition. Its order is preserved
  and reflected by the same elementary map on the two literal order
  graph codes.
* Successful canonical decoding transfers by the pure decoder-domain
  formula. Uniqueness of canonical source codes then constructs a single
  `nameImage` with pointwise decoder naturality. Transfer of the pure
  uniform HS guard proves `mapsPool`; both facts are conclusions.
* Using one source formula environment and its ground-elementary image,
  `forcing_iff` applies `compile_correct` in both presentations. It
  preserves and reflects the exact existing symmetric forcing relation,
  including negation and quantification over admitted names, without
  requiring that all target names or conditions are images.
* `productLiftData` constructs the existing lift record, deriving
  `mapsForcing` and `mapsPool`. It takes the separate genericity input
  and the physical condition-code identification
  `map(enc p) = encTarget(p, tailOne)`; it does not assert the Easton
  product factorization.
* `ofGroundCollapse` instantiates the elementary map with the actual
  collapsed ground-ultrapower diagonal on the genuine source/target
  carriers. `groundCollapse_fixes_lowRank` proves literal fixation of
  all sets of rank below an inaccessible κ by κ-completeness and
  well-founded induction, not just fixation of ordinals. It discharges
  the head fixation half of `factorCode` once a concrete code-rank bound
  is given.

Remaining concrete interfaces: build the source and target presentations,
identify the exact image of their parameter sets, identify the
empty-tail encoding and prove the rank bound on condition codes, and
supply the relevant generics. This does not claim a construction over
arbitrary ill-founded ground models or a relative consistency theorem.

