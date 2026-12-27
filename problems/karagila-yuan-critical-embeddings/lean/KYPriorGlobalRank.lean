import KYPriorGlobalSupport
import KYPriorOrdinalShift

set_option maxHeartbeats 850000
set_option Elab.async false

/-! Actual rank bounds for the prior-ground global graph and each
zero-row selector, even when the prior model is countable externally. -/
namespace KYGroundModel.PriorGlobalRank

open KYForcingNames GroundDischarge GroundHS
open PriorEastonConditions PriorEastonForcingCodes PriorEastonAtomicRows
open PriorEastonFamilyAdmission PriorEastonFamilyHS PriorGlobalNames
open PriorEastonAssembly (StageData zero)
open PriorEastonStages
open CriticalSentenceParts (GraphFunction)
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C
variable {Q : GroundType C}
local notation "ℙ" => Typed Q.val

theorem kuratowski_rank_le (x y : ZFSet.{u}) (ξ : Ordinal.{u})
    (hx : x.rank≤ξ) (hy : y.rank≤ξ) :
    (ZFSet.pair x y).rank≤Order.succ (Order.succ ξ) := by
  rw [ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,ZFSet.rank_pair]
  exact max_le
    (Order.succ_le_succ (Order.succ_le_succ hx))
    (Order.succ_le_succ (max_le (Order.succ_le_succ hx) (Order.succ_le_succ hy)))

include M in
theorem internal_limit_rank {Ω K : T} (hΩ : Ω.val=KYFinalRank.ωSet)
    (hK : Inaccessible C Ω K) (ξ : Ordinal.{u}) (hξ : ξ<K.val.rank) :
    Order.succ ξ<K.val.rank := by
  have hKo := hK.2.1.1.1
  have hξ' : ξ.toZFSet∈K.val := by
    rw [←hKo.toZFSet_rank_eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ
  let β : T := ⟨ξ.toZFSet,C.transitive hξ' K.property⟩
  have hs := PriorOrdinalShift.internal_cardinal_succ_closed C (M:=M) Ω K hΩ hK.1 hK.2.1.1 β hξ'
  change insert ξ.toZFSet ξ.toZFSet∈K.val at hs
  have hRank := ZFSet.rank_lt_of_mem hs
  rw [ZFSet.rank_insert,Ordinal.rank_toZFSet,max_eq_left (Order.le_succ _)] at hRank
  exact hRank

theorem row_value_rank_le (top : ℙ) (a n i α : T)
    {F : Set ℙ} (htop : top∈F) :
    (Name.val F (rowName C M top a n i α)).rank≤α.val.rank :=
  ZFSet.rank_mono (fun _ hd => ((rowName_val_iff C M htop).mp hd).1)

theorem block_value_rank_le (top : ℙ) (a n α : T)
    {F : Set ℙ} (htop : top∈F) :
    (Name.val F (blockName C M top a n α)).rank≤Order.succ α.val.rank := by
  apply ZFSet.rank_le_iff.mpr
  intro x hx
  obtain ⟨i,_,rfl⟩ := (blockName_val C M top a n α htop x).mp hx
  exact (row_value_rank_le C M top a n i α htop).trans_lt (Order.lt_succ _)

theorem family_value_rank_le (top : ℙ) (a α Ω : T)
    {F : Set ℙ} (htop : top∈F) :
    let ξ := max Ω.val.rank (Order.succ α.val.rank)
    (Name.val F (familyName C M top a α Ω)).rank≤
      Order.succ (Order.succ (Order.succ ξ)) := by
  intro ξ
  apply ZFSet.rank_le_iff.mpr
  intro x hx
  obtain ⟨n,hn,rfl⟩ := (familyName_val C M top a α Ω htop x).mp hx
  exact (kuratowski_rank_le _ _ ξ ((ZFSet.rank_lt_of_mem hn).le.trans (le_max_left _ _))
    ((block_value_rank_le C M top a n α htop).trans (le_max_right _ _))).trans_lt (Order.lt_succ _)

theorem indexed_value_rank_le (selector : Bool)
    {A Ω K L R : T} (hΩ : Ω.val=KYFinalRank.ωSet) (hK : Inaccessible C Ω K)
    (S : StageData C Ω K A L R) (top : ℙ) (n i : T)
    {F : Set ℙ} (htop : top∈F) :
    (Name.val F (indexedName C M selector S.graph top Ω n i)).rank≤K.val.rank := by
  have hs := internal_limit_rank C M hΩ hK
  apply ZFSet.rank_le_iff.mpr
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (indexedName_val C M selector S.graph top Ω n i htop x).mp hx
  let α := boundAt C S.graph a ha
  have hLα := boundAt_edge C S.graph a ha
  have hα : α.val∈K.val := ((S.successor a α).mp hLα).2.1
  have haRank := ZFSet.rank_lt_of_mem ((S.active a).mp ha).1
  have hαRank := ZFSet.rank_lt_of_mem hα
  have hΩRank := ZFSet.rank_lt_of_mem hK.1
  have hc : (Name.val F (childName C M selector top a n i α Ω)).rank<K.val.rank := by
    cases selector
    · let ξ := max Ω.val.rank (Order.succ α.val.rank)
      have hl : ξ<K.val.rank := max_lt hΩRank (hs _ hαRank)
      exact (family_value_rank_le C M top a α Ω htop).trans_lt (hs _ (hs _ (hs _ hl)))
    · exact (row_value_rank_le C M top a n i α htop).trans_lt hαRank
  have hb := max_lt haRank hc
  exact (kuratowski_rank_le a.val _ _ (le_max_left _ _) (le_max_right _ _)).trans_lt
    (hs _ (hs _ hb))

theorem global_and_selectors_rank_le
    {A Ω K L R : T} (hΩ : Ω.val=KYFinalRank.ωSet) (hK : Inaccessible C Ω K)
    (S : StageData C Ω K A L R) (top : ℙ)
    {F : Set ℙ} (htop : top∈F) :
    (Name.val F (globalFamilyName C M S.graph top Ω)).rank≤K.val.rank ∧
      ∀ n : T, (Name.val F (selectorName C M S.graph top Ω n)).rank≤K.val.rank :=
  ⟨indexed_value_rank_le C M false hΩ hK S top _ _ htop,
    fun n => indexed_value_rank_le C M true hΩ hK S top n _ htop⟩

#print axioms global_and_selectors_rank_le

end
end KYGroundModel.PriorGlobalRank
