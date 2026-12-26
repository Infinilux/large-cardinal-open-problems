import Goldberg.ScottLemma211

/- These endpoints reason only about internal ZF model sets. Some
dependencies carry Lean-metatheoretic Classical.choice; no internal
axiom of choice is assumed by the theorems. The original Audit.lean
retains its stricter list of allowed axioms. -/
#print axioms Goldberg.Internal.no_critical_onto_of_full
#print axioms Goldberg.Internal.no_critical_injection_of_full
#print axioms Goldberg.Internal.injection_of_cofinal_subset
#print axioms Goldberg.Internal.full_spectrum_bounded
#print axioms Goldberg.Internal.scottRank_exists_below
#print axioms Goldberg.Internal.scottRank_exists
#print axioms Goldberg.Internal.scottRank_unique
#print axioms Goldberg.Internal.low_equinumerous_of_scottBound
#print axioms Goldberg.Internal.scott_small_representative
#print axioms Goldberg.Internal.scottType_exists
#print axioms Goldberg.Internal.scottSpectrum_exists
#print axioms Goldberg.Internal.scottSpectrum_surjection
#print axioms Goldberg.Internal.graphFull_power
#print axioms Goldberg.Internal.graphFull_scottSpectrum
#print axioms Goldberg.Internal.scottSpectrum_bounded_of_full
#print axioms Goldberg.Internal.localScottBound_iff
#print axioms Goldberg.Internal.localScottRank_iff
#print axioms Goldberg.Internal.scottRank_map
#print axioms Goldberg.Internal.scottSpectrum_inside_limit
#print axioms Goldberg.Internal.scottRank_inside_limit
#print axioms Goldberg.Internal.scottRank_equinumerous
#print axioms Goldberg.Internal.graph_image_equinumerous
#print axioms Goldberg.Internal.scott_small_of_closed_embedding
#check Goldberg.Internal.scott_small_of_closed_embedding
