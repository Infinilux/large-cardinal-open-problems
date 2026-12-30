import KYPortableChartCutAgreement
import KYPortableChartMahlo
import KYSyntacticMeasuredSquare

/-! The actual literal critical point is Mahlo in the ground and its
normal ultrapower target; in particular it is not an active Easton stage. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open PriorEastonStages (mahloAt inaccessibleAt activeAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 460000

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R)

include N in
theorem target_mahlo_of_small_sets {ω k : B}
    (hK : CodedOrdinal R (e.map k)) (hNew : IsInaccessible S ω k)
    (hOld : realize R (mahloAt (0 : Fin 2) 1) ![e.map ω,e.map k])
    (ownsSmall : ∀ X : A, (∀ p, R p X → ∃ z : B, e.map z=p) →
      (∃ F, CodedInjection R M X (e.map k) F) → ∃ z : B, e.map z=X) :
    realize S (mahloAt (0 : Fin 2) 1) ![ω,k] := by
  apply (realize_mahlo_internal S ω k).2
  refine ⟨hNew,?_⟩
  intro d hd
  have hdOld := EndExtension.club_map R S e hd
  obtain ⟨a,had,hIa⟩ :=
    ((realize_mahlo_internal R (e.map ω) (e.map k)).1 hOld).2 _ hdOld
  obtain ⟨a',ha',eA⟩ := e.lift_member d a had
  refine ⟨a',ha',?_⟩
  apply InternalZF.EndExtension.inaccessibleAt_reflect_of_small_sets S N R e M
  · change realize R (inaccessibleAt (0 : Fin 2) 1) ![e.map ω,e.map a']
    rw [eA]
    exact hIa
  · intro X hp hSmall
    obtain ⟨F,hF⟩ := hSmall
    have hSub : sub R (e.map a') (e.map k) := by
      rw [eA]
      intro p hp'
      exact hK.1 p a hp' (hdOld.1 a had)
    obtain ⟨G,hG⟩ := coded_inclusion R M hSub
    exact ownsSmall X hp (coded_compose R M hF hG)

#print axioms target_mahlo_of_small_sets
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
open InternalLos InternalSeed KYGroundModel GroundDischarge GroundHS ZFSyntax
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown NamedChoice)
open PriorEastonStages (inaccessibleAt mahloAt activeAt)
open InternalAtomic.PortableEaston
open scoped Classical

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
variable (C : PortableCandidate.Certificate R M K U)
local notation "S" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
local notation "e" => chartTarget_inclusion R M (K:=K) (U:=U)
local notation "N" => chartTarget_ZF R M C
local notation "j" => PortableCandidate.diagonalMap R M C

theorem actual_chart_literal_mahlo {I : A} (AC : NamedChoice R M)
    (hU : CompleteMeasure R M K U) (hK : CodedInitial R M K)
    (hω : R (InternalOmega.omega R M) K) (hPN : PressesDown R M K U)
    (seed : ChartIdentitySeed R M (K:=K) (U:=U) I) :
    realize R (mahloAt (0 : Fin 2) 1) ![InternalOmega.omega R M,K] ∧
      realize S (mahloAt (0 : Fin 2) 1) ![j (InternalOmega.omega R M),literalK R M seed] := by
  let ω := InternalOmega.omega R M
  let k := literalK R M seed
  have hOld := realizes_measured_inaccessible R M hU hK AC hω
  have fix := actual_diagonal_literal_below R M hU C hK.1
  have hI := chart_literal_inaccessible R M C AC seed fix hOld
  have hm : S k (j K) := actual_diagonal_moves_index R M hU C hK hω hPN
  have hlim : Unbounded R K K := by
    intro x hx
    have hs := CompleteMeasure.limit_index R M hU hK.1 x hx
    exact ⟨InternalOmega.succ R M x,hs,(InternalOmega.mem_succ R M x x).2 (Or.inl rfl),hs⟩
  have hjElem : Elementary R S j := fun φ ρ => PortableCandidate.diagonal_elementary_native R M C φ ρ
  have hMahlo := source_mahlo_of_literal_target R S e j hjElem (k:=k) rfl hm fix hlim hOld hI
  refine ⟨hMahlo,?_⟩
  apply target_mahlo_of_small_sets R M S N e (ω:=j ω) (k:=k) hK.1 hI
  · change realize R (mahloAt (0 : Fin 2) 1) ![(j ω).val,K]
    rw [fix ω hω]
    exact hMahlo
  · exact chart_owns_small_cut R M C AC seed fix

theorem actual_chart_literal_not_active {I : A} (AC : NamedChoice R M)
    (hU : CompleteMeasure R M K U) (hK : CodedInitial R M K)
    (hω : R (InternalOmega.omega R M) K) (hPN : PressesDown R M K U)
    (seed : ChartIdentitySeed R M (K:=K) (U:=U) I) :
    ¬ realize S (activeAt (0 : Fin 2) 1) ![j (InternalOmega.omega R M),literalK R M seed] :=
  fun h => h.2 (actual_chart_literal_mahlo R M C AC hU hK hω hPN seed).2

#print axioms actual_chart_literal_mahlo
#print axioms actual_chart_literal_not_active
end KaragilaYuan.SyntacticForcingModel.InternalZF.PortableGroundUltrapower
