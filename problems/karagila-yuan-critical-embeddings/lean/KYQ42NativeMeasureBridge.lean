import KYQ42Theory
import KYPriorNormalizeMeasure
import KYPriorChosenNativeQ41

set_option Elab.async false
set_option maxHeartbeats 650000

/-! Exact source predicate normalization in the proper native model.
Local GCH must still hold at the same κ; the theorem does not setup a
source model from mere consistency, or change its cardinal arithmetic. -/
namespace KYGroundModel.Q42Theory
open GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open GlobalUltrapowerSentence
open PriorEastonStages (SuccCard InternalPower Bij)
open PriorEastonPresentation
open PriorGroundUltrapower (GroundWellOrdering)
open PriorNormalizeMeasure
open KYFinalRank (ωSet)
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P}
local notation "T" => GroundType C

def GroundPlainLocalGCH (C : CodedGround P) : Prop :=
  ∃ Ω κ U : GroundType C, Ω.val = Ordinal.omega0.{u}.toZFSet ∧
    UncountableCardinal C κ Ω ∧ MeasureOn C κ U ∧ GroundLocalGCH C κ

theorem ground_prepared_iff_plain_local (M : GroundModelZF C) (AC : GroundWellOrdering C) :
    GroundPrepared C ↔ GroundPlainLocalGCH C := by
  constructor
  · rintro ⟨Ω,κ,U,hΩ,hκ,hU,hGCH⟩
    exact ⟨Ω,κ,U,hΩ,hκ,measure_of_normal C hU,hGCH⟩
  · rintro ⟨Ω,κ,U,hΩ,hκ,hU,hGCH⟩
    obtain ⟨_,V,_,_,hV⟩ := normalize_prior_measure M AC Ω κ U hΩ hκ.2.1 hκ.1 hU
    exact ⟨Ω,κ,V,hΩ,hκ,hV,hGCH⟩

theorem ground_realizes_prepared_iff_plain_local (M : GroundModelZF C) (AC : GroundWellOrdering C) :
    RealizesTheory (GroundMem (C:=C)) preparedTheory ↔ GroundPlainLocalGCH C :=
  (ground_realizes_prepared_iff C M).trans <|
    (and_iff_right M).trans ((and_iff_right AC).trans (ground_prepared_iff_plain_local M AC))

/-- Native Q4.1 setup with a genuinely non-normal source input.
As in the normal endpoint, external head genericity is still input. -/
theorem chosen_native_Q41_setup_of_plain_measure (M : GroundModelZF C) (AC : GroundWellOrdering C)
    {Ω K U Θ B Pow G : T} (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hK : K.val.IsOrdinal)
    (hU : MeasureOn C K U) (hΘ : SuccCard C B K Θ)
    (hPow : InternalPower C K Pow) (hG : Bij C G Θ Pow) :
    Nonempty (ChosenNativeQ41Setup (M:=M) Ω K) := by
  obtain ⟨_,V,_,_,hV⟩ := normalize_prior_measure M AC Ω K U hΩ hΩK hK hU
  exact exists_chosen_native_Q41_setup (M:=M) AC hΩ hΩK hK hV hΘ hPow hG

theorem chosen_native_Q41_setup_of_exact_plain_source (M : GroundModelZF C)
    (AC : GroundWellOrdering C) (H : GroundPlainLocalGCH C) :
    ∃ Ω κ : T, Ω.val = ωSet ∧ UncountableCardinal C κ Ω ∧
      Nonempty (ChosenNativeQ41Setup (M:=M) Ω κ) := by
  obtain ⟨Ω,κ,U,hΩ,hκ,hU,B,Θ,Pow,G,hΘ,hPow,hG⟩ := H
  exact ⟨Ω,κ,hΩ,hκ,chosen_native_Q41_setup_of_plain_measure M AC hΩ hκ.2.1 hκ.1 hU hΘ hPow hG⟩

#print axioms ground_prepared_iff_plain_local
#print axioms ground_realizes_prepared_iff_plain_local
#print axioms chosen_native_Q41_setup_of_exact_plain_source
end KYGroundModel.Q42Theory

