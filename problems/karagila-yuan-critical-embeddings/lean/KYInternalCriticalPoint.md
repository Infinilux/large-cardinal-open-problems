# The critical point of the W-internal ultrapower

`KYInternalCriticalPoint.lean` uses `InternalLos` and
`KYFactorZFSetBridge`, not the ambient `Filter.Germ` ultrapower.
Its final theorem is
`KaragilaYuan.InternalLos.elementary_ultrapower_with_critical`.

* The source index type is the actual ordinal initial segment
  `Set.Iio κ.ord`. In a transitive source, admitting the one endpoint
  automatically admits every smaller ordinal, via
  `OrdinalCodes.ofTransitive`.
* For any internal function, Separation makes each ordinal fiber a
  named set. Completeness is applied only after **the whole family**
  of complements of the earlier fibers is certified as W-coded.
  The index size is proved less than κ. Thus an element below a lower
  diagonal ordinal is a lower constant; ordinal induction identifies
  the genuine ZFSet values of all lower constants. Nonprincipality and
  the same named completeness give all strict tails.
* The identity graph is separately required to be W-admissible.
  Pressing down is stated only for admissible graphs with ordinal
  values in κ. An arbitrary representative regressive on a large set
  is restricted there, and filled by one fixed ordinal on the
  complement, using internal graph restriction, constants and union.
  No assumption about an external ordinal function is used.
* The predecessors of the identity class are precisely the lower
  constants. Its actual transitive collapse is κ. The identity class
  is a member of the diagonal endpoint, so the endpoint moves strictly
  upwards. The image endpoint is proved to remain an ordinal in the
  actual transitive ZFSet target, and the diagonal is elementary.

The theorem requires the derived-lift factor and labeled ordinal codes,
U-choice, named κ-completeness, normality on internal ordinal graphs,
nonprincipality, and the specified graph closures. It does not assert
that the hybrid Easton construction already instantiates all of them.

Strict verification passed with
`--trust=0 -DwarningAsError=true` against checked
`KYFactorZFSetBridge` and Mathlib ZFC Ordinal imports. Only the
standard three axioms are used.

