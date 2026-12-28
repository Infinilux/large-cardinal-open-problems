import KYOriginalHighClosure
import KYOriginalEastonMerge
import KYPortableLiteralFactorProduct
import KYSyntacticOrdinaryChoiceOrder

/-! Ground-model floor closure and exact least-active split for the paper's
Add(α,α) Easton product. At an active floor itself, its coordinate belongs
to the closed tail. No successor-cardinal bound and no missing-stage
assumption is needed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "edge₀" => InternalSeed.Edge R M

theorem history_union_lower_bound_at_floor
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    {floor Q a F D Ω L Bit Cuts : A} (pool : Pool R M Q D Ω L Bit Cuts)
    (hfloor : CodedOrdinal R floor) (ha : R a floor)
    (hF : FunctionCode R M F a Q) (hDesc : CodedDescending R M Q a F)
    (width : WidthIdentity R D L)
    (hCuts : ∀ δ, R δ Cuts → R (InternalOmega.zero R M) δ ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ))
    (hStage : ∀ α, R α D → R (InternalOmega.zero R M) α ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => α) ∧ CodedStrongLimit R M α)
    (high : ∀ i q α, edge₀ F i q → R α D → Active R M q α → ¬ R α floor) :
    ∃ p, R p Q ∧ HistoryUnion R M F p ∧ BelowHistory R M Q F p := by
  obtain ⟨p,hP⟩ := exists_history_union R M F
  have hO := CodedOrdinal.member R M hfloor ha
  refine ⟨p,(pool p).2 ⟨history_union_valid R M pool hF hP,
    history_union_partial R M pool hO hF hDesc hP,?_,?_⟩,hP,history_union_below R M hP⟩
  · intro δ hδ
    obtain ⟨hz,hReg⟩ := hCuts δ hδ
    have hI : CodedInitial R M δ :=
      (realize_cardAt_internal R M 0 (fun _ : Fin 1 => δ)).1 hReg.1
    by_cases h : R floor δ
    · exact history_union_bounded_at_regular_cut R M AC pool hF hP hδ (hI.1.1 a floor ha h) hReg
    · have hSub := CodedOrdinal.sub_of_not_mem R M hI.1 hfloor h
      refine ⟨InternalOmega.zero R M,hz,fun α hα hαδ hAct => ?_⟩
      obtain ⟨i,q,he,hA⟩ := (history_union_active R M hP).1 hAct
      exact (high i q α he hα hA (hSub _ hαδ)).elim
  · intro α hα
    obtain ⟨hzero,hReg,hSL⟩ := hStage α hα
    have hI : CodedInitial R M α :=
      (realize_cardAt_internal R M 0 (fun _ : Fin 1 => α)).1 hReg.1
    have hL : FiniteRowTransfer.Edge R L α α := (width α α).2 ⟨hα,rfl⟩
    obtain ⟨X,hX⟩ := exists_coordinateSlice R M p α
    by_cases h : ∃ i q, edge₀ F i q ∧ Active R M q α
    · obtain ⟨i,q,he,hA⟩ := h
      have hLen : R a α :=
        CodedOrdinal.sub_of_not_mem R M hfloor hI.1 (high i q α he hα hA) a ha
      obtain ⟨b,hb,hCand⟩ := common_small_slice_bound R M AC pool hF width hα hLen hReg
      obtain ⟨B,G,hG,hRead⟩ := choose_bounded_slice_injections R M AC hCand
      obtain ⟨ξ,Sq,hξ,hSq⟩ := product_below_strong_limit R M hI.1 hLen hb hSL
      obtain ⟨J,hJ⟩ := history_union_slice_injects_bounded R M hO hF hP hX hG hRead hSq
      exact ⟨α,X,J,ξ,hξ,hL,hX,hJ⟩
    · have hEmpty : sub R X (InternalOmega.zero R M) := by
        intro z hz
        obtain ⟨hzp,t,et⟩ := (hX z).1 hz
        exact (h ((history_union_active R M hP).1 ⟨t,et ▸ hzp⟩)).elim
      obtain ⟨J,hJ⟩ := coded_inclusion R M hEmpty
      exact ⟨α,X,J,InternalOmega.zero R M,hzero,hL,hX,hJ⟩

theorem original_add_floor_prefix_closed
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    {floor Q T D L Cuts : A} (hfloor : CodedOrdinal R floor)
    (pool : ∀ p, R p Q ↔ AddEastonCondition R M p D Cuts)
    (tail : SidePool R M false floor Q T) (width : WidthIdentity R D L)
    (hCuts : ∀ δ, R δ Cuts → R (InternalOmega.zero R M) δ ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ))
    (hStage : ∀ α, R α D → R (InternalOmega.zero R M) α ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => α) ∧ CodedStrongLimit R M α) :
    CodedPrefixClosure R M floor T := by
  let z := InternalOmega.zero R M
  have P : Pool R M Q D (single R M z) L (upair R M z (InternalOmega.succ R M z)) Cuts :=
    fun p => (pool p).trans (condition_iff_add R M p D L Cuts width).symm
  intro a F ha hF hDesc
  have hFQ : FunctionCode R M F a Q := by
    refine ⟨?_,?_,hF.single⟩
    · intro i hi
      obtain ⟨p,hp,h⟩ := hF.total i hi
      exact ⟨p,((tail p).1 hp).1,h⟩
    · intro z hz
      obtain ⟨i,p,hi,hp,h⟩ := hF.entries z hz
      exact ⟨i,p,hi,((tail p).1 hp).1,h⟩
  have hDescQ : CodedDescending R M Q a F := by
    intro i j p q hi hj hij _ _ e e'
    exact hDesc i j p q hi hj hij (history_edge_typed R M hF e).2
      (history_edge_typed R M hF e').2 e e'
  have hEach (i q α : A) (eq : edge₀ F i q) (_ : R α D) (hA : Active R M q α) :
      ¬ R α floor := by
    obtain ⟨y,hy⟩ := hA
    obtain ⟨b,w,hbw,hb⟩ := ((tail q).1 (history_edge_typed R M hF eq).2).2 _ hy
    have e := (pair_inj R M hbw).1
    exact e.symm ▸ hb
  obtain ⟨p,hp,hUnion,hBelow⟩ :=
    history_union_lower_bound_at_floor R M AC P hfloor ha hFQ hDescQ width hCuts hStage hEach
  refine ⟨p,(tail p).2 ⟨hp,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,q,e,hxq⟩ := (hUnion x).1 hx
    exact ((tail q).1 (history_edge_typed R M hF e).2).2 x hxq
  · intro p' hp' h
    exact hBelow p' ((tail p').1 hp').1 h

#print axioms history_union_lower_bound_at_floor
#print axioms original_add_floor_prefix_closed
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
