import KYPortableOrdinaryReplacement
import KYSyntacticInternalRankBounds
import KYQ42HenkinCompleteness

/-! The verified, actual preparatory collapse for Karagila–Yuan Q4.2.
No externally well-founded source model or supplied generic is needed.
Only the main symmetric forcing certificate remains to be constructed. -/
namespace KYGroundModel.Q42Composition

open KaragilaYuan.SyntacticForcingModel.InternalZF
open KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTrivial
open Q42Theory Q42Deduction
set_option Elab.async false

theorem sourcePreparation : SourcePreparation :=
  sourcePreparation_of_ordinary_replacement (fun T hT R M K D Q pool =>
    @ordinaryForcesReplacement_of_ranks T hT R M Q _
      (actual_internal_rank_bounds R M) K D _ pool)

theorem relative_Con_of_prepared_forcing (force : PreparedForcing) :
    SyntacticallyConsistent sourceTheory → SyntacticallyConsistent targetTheory :=
  Q42Henkin.relative_Con_of_preparation_forcing sourcePreparation force

#print axioms sourcePreparation
#print axioms relative_Con_of_prepared_forcing
end KYGroundModel.Q42Composition
