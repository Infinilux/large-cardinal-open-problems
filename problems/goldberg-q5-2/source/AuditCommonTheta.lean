import Goldberg.QuotientCommonTheta

/-! Standalone audit for the native ZF joint-closure and quotient
threshold chain. Replay with Lean 4.36.0 and the pinned YesMetaZFC:
`lake env lean -DwarningAsError=true AuditCommonTheta.lean`.
Permitted dependencies: at most propext, Classical.choice,
Quot.sound. Classical.choice here is Lean's metatheory; none of the
object-language hypotheses requires the axiom of choice. -/
#print axioms Goldberg.Internal.no_failureFrom_of_tailClosed
#print axioms Goldberg.Internal.jointGamma_upward
#print axioms Goldberg.Internal.jointGamma_unbounded
#print axioms Goldberg.Internal.critical_regular
#print axioms Goldberg.Internal.common_joint_closure
#print axioms Goldberg.Internal.calibrated_supply_of_tailClosed
#print axioms Goldberg.Internal.uniform_small_parameters
#print axioms Goldberg.Internal.eligible_types_set
#print axioms Goldberg.Internal.common_scott_theta_unbounded
#print axioms Goldberg.Internal.exactQuotient_exists
#print axioms Goldberg.Internal.quotient_common_theta
