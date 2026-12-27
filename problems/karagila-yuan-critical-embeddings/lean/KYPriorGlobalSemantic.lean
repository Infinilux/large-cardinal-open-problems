import KYPriorGlobalSupport
import KYFinalRankSelector

set_option maxHeartbeats 700000
set_option Elab.async false

/-! The exact old-model hypotheses for the rank-obstruction transfer:
all source selectors genuinely select, and the attained stage graphs
are functional and have precisely the expected index domain. -/
namespace KYGroundModel.PriorGlobalSemantic

open KYForcingNames GroundDischarge GroundHS
open PriorEastonConditions PriorEastonForcingCodes
open PriorEastonAssembly (StageData zero)
open PriorEastonFamilyAdmission PriorEastonFamilyHS PriorGlobalNames PriorGlobalSupport
open CriticalSentenceParts (GraphFunction)
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val
variable {A Ω K L R : GroundType C}

theorem indexed_rowsOn (selector : Bool) (hL : GraphFunction L.val A.val K.val)
    (top : ℙ) (Ω n i : T) {F : Set ℙ} (htop : top∈F) :
    KYFinalRank.RowsOn A.val (Name.val F (indexedName C M selector hL top Ω n i)) := by
  refine ⟨?_,?_⟩
  · intro a x h
    obtain ⟨b,hb,he⟩ := (indexedName_val C M selector hL top Ω n i htop _).mp h
    exact ((ZFSet.pair_injective he).1).symm ▸ hb
  · intro a x y hx hy
    obtain ⟨b,hb,h₁⟩ := (indexedName_val C M selector hL top Ω n i htop _).mp hx
    obtain ⟨c,hc,h₂⟩ := (indexedName_val C M selector hL top Ω n i htop _).mp hy
    obtain ⟨hab,hx'⟩ := ZFSet.pair_injective h₁
    obtain ⟨hac,hy'⟩ := ZFSet.pair_injective h₂
    have eq : b=c := Subtype.ext (hab.symm.trans hac)
    subst c
    exact hx'.trans hy'.symm

theorem family_rowsOn (top : ℙ) (a α Ω : T) {F : Set ℙ} (htop : top∈F) :
    KYFinalRank.RowsOn Ω.val (Name.val F (familyName C M top a α Ω)) := by
  refine ⟨?_,?_⟩
  · intro n x h
    obtain ⟨k,hk,he⟩ := (familyName_val C M top a α Ω htop _).mp h
    exact ((ZFSet.pair_injective he).1).symm ▸ hk
  · intro n x y hx hy
    obtain ⟨j,hj,h₁⟩ := (familyName_val C M top a α Ω htop _).mp hx
    obtain ⟨k,hk,h₂⟩ := (familyName_val C M top a α Ω htop _).mp hy
    obtain ⟨hnj,hx'⟩ := ZFSet.pair_injective h₁
    obtain ⟨hnk,hy'⟩ := ZFSet.pair_injective h₂
    have eq : j=k := Subtype.ext (hnj.symm.trans hnk)
    subst k
    exact hx'.trans hy'.symm

theorem actual_source_selects (hΩ : Ω.val=KYFinalRank.ωSet)
    (stages : StageData C Ω K A L R)
    (top : ℙ) {F : Set ℙ} (htop : top∈F) (n : T) (hn : n.val∈Ω.val) :
    KYFinalRank.SelectsAtEveryCoord A.val
      (Name.val F (globalFamilyName C M stages.graph top Ω))
      (Name.val F (selectorName C M stages.graph top Ω n)) n.val := by
  intro a ha
  exact selector_actual_value C M hΩ stages top htop ⟨a,C.transitive ha A.property⟩ n ha hn

theorem globalFamily_functional (hL : GraphFunction L.val A.val K.val)
    (top : ℙ) (Ω : T) {F : Set ℙ} (htop : top∈F) :
    KYFinalRank.Functional (Name.val F (globalFamilyName C M hL top Ω)) :=
  (indexed_rowsOn C M false hL top Ω (zero C M) (zero C M) htop).2

theorem selector_functional (hL : GraphFunction L.val A.val K.val)
    (top : ℙ) (Ω n : T) {F : Set ℙ} (htop : top∈F) :
    KYFinalRank.Functional (Name.val F (selectorName C M hL top Ω n)) :=
  (indexed_rowsOn C M true hL top Ω n (zero C M) htop).2

#print axioms actual_source_selects
#print axioms globalFamily_functional

end
end KYGroundModel.PriorGlobalSemantic
