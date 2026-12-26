import Goldberg.BerkeleyQuotient

/- Standalone strict audit of the quotient side of the ordinary
rank-Berkeley argument. Run with:
  lake env lean -DwarningAsError=true AuditBerkeleyQuotient.lean
  lake env leanchecker --fresh Goldberg.BerkeleyQuotient

The final two statements have no high-map, δ-fixation, club, reflection,
or parameter-closure assumption. ExactQuotient and ScottType identify
the given model sets; their existence is proved as audited below. -/

#check Goldberg.Internal.OrdinaryRankBerkeley
#check Goldberg.Internal.quotientScott_at_of_ordinary
#check Goldberg.Internal.quotientScott_tailClosed
#print axioms Goldberg.Internal.omega_surjective_full
#print axioms Goldberg.Internal.countable_full
#print axioms Goldberg.Internal.countable_subset_fixed
#print axioms Goldberg.Internal.quotient_members_fixed_of_club
#print axioms Goldberg.Internal.fixedOrdinals_omegaClub
#print axioms Goldberg.Internal.exactQuotient_exists
#print axioms Goldberg.Internal.exactQuotient_unique
#print axioms Goldberg.Internal.exactQuotient_pointwise_fixed
#print axioms Goldberg.Internal.scottType_exists
#print axioms Goldberg.Internal.scottType_fixed_of_full
#print axioms Goldberg.Internal.leastQuotientBad_exists
#print axioms Goldberg.Internal.leastQuotientBad_unique
#print axioms Goldberg.Internal.no_quotient_bad
#print axioms Goldberg.Internal.quotientScott_at_of_ordinary
#print axioms Goldberg.Internal.quotientScott_tailClosed