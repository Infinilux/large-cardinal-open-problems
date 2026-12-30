import KYPortableGroundUltraCertificate
import KYPortableGroundUltraMathlib
import KYPortableCandidateLos

/-! The actual arbitrary-model ground ultrapower collapses to the pure
definable union of its bounded chart ranges *inside the same source*.
The resulting diagonal is the actual Mathlib elementary embedding.
There is still no assertion of external well-foundedness. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

open FirstOrder InternalLos KYGroundModel Q42Theory ZFSyntax
open KYFinalRank (memLanguage)
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure)
open scoped Classical FirstOrder
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
variable (AC : NamedChoice R M) (hU : CompleteMeasure R M K U)
variable (hωK : R (InternalOmega.omega R M) K)

local notation "C" => actual_ground_candidate_certificate R M AC hU hωK
local notation "T" => Subtype (FiniteRowTransfer.Range R K U)
local notation "S" => FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R

def collapsedDiagonal : A → T := PortableCandidate.diagonalMap R M C

def actualCollapsedGroundMap : ActualReduced R M K hU → T :=
  PortableCandidate.collapseMap R M C

theorem actualCollapsedGroundMap_bijective :
    Function.Bijective (actualCollapsedGroundMap R M AC hU hωK) :=
  PortableCandidate.collapseMap_bijective R M C

theorem actualCollapsedGroundMap_mem (x y : ActualReduced R M K hU) :
    S (actualCollapsedGroundMap R M AC hU hωK x) (actualCollapsedGroundMap R M AC hU hωK y) ↔
      actualMem R M K hU x y :=
  PortableCandidate.collapseMap_mem R M C x y

theorem actualCollapsedGroundMap_diagonal (a : A) :
    actualCollapsedGroundMap R M AC hU hωK (actualDiagonal R M K hU a) =
      collapsedDiagonal R M AC hU hωK a :=
  PortableCandidate.collapseMap_diagonal R M C a

theorem collapsedDiagonal_elementary {n} (φ : Formula n) (ρ : Fin n → A) :
    realize S φ (collapsedDiagonal R M AC hU hωK ∘ ρ) ↔ realize R φ ρ :=
  PortableCandidate.diagonal_elementary_native R M C φ ρ

def actualGroundCollapsingEmbedding :
    @Language.ElementaryEmbedding memLanguage A T (membershipStructure R) (membershipStructure S) :=
  portableMembershipEmbedding R S (collapsedDiagonal R M AC hU hωK)
    (collapsedDiagonal_elementary R M AC hU hωK)

include M in
theorem actualGround_range_transitive :
    FiniteRowTransfer.Transitive R (FiniteRowTransfer.Range R K U) :=
  PortableCandidate.range_transitive R M K U

include AC hU hωK in
theorem collapsedGround_realizes_theory (E : StandardTheory) (hE : RealizesTheory R E) :
    RealizesTheory S E := by
  intro φ hφ
  have ht := (collapsedDiagonal_elementary R M AC hU hωK φ Axioms.emptyEnv).2 (hE φ hφ)
  have he : collapsedDiagonal R M AC hU hωK ∘ Axioms.emptyEnv = Axioms.emptyEnv :=
    funext (fun i => i.elim0)
  exact he ▸ ht

#print axioms actualGroundCollapsingEmbedding
#print axioms actualCollapsedGroundMap_bijective
#print axioms actualCollapsedGroundMap_mem
#print axioms actualGround_range_transitive
end
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower

