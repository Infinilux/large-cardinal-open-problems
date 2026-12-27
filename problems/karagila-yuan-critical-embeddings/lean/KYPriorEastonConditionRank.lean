import KYPriorEastonBoundedScope

set_option maxHeartbeats 450000
set_option Elab.async false

/-! Rank consequence of actual bounded tuple scopes: all genuine
condition codes belong to the one actual internal V_K set. This result
is separate from the owned cardinal injection of the condition pool. -/
namespace KYGroundModel.PriorEastonSize
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonAssembly (StageData bits)
open KYGroundModel.PriorOrdinalShift (internal_cardinal_succ_closed)
open KYFinalRank (ωSet)
open Ordinal
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C

include M in
theorem scope_rank_succ_closed {Ω γ : T} (hΩ : Ω.val=ωSet) (hΩγ : Ω.val∈γ.val)
    (hc : Cardinal C γ) (o : Ordinal.{u}) (ho : o<γ.val.rank) : Order.succ o<γ.val.rank := by
  have hmem : o.toZFSet∈γ.val :=
    (ZFSet.IsOrdinal.rank_lt_iff_mem (ZFSet.isOrdinal_toZFSet o) hc.1).1 ((Ordinal.rank_toZFSet o).symm ▸ ho)
  let x : T := ⟨o.toZFSet,C.transitive hmem γ.property⟩
  have hs := internal_cardinal_succ_closed C (M:=M) Ω γ hΩ hΩγ hc x hmem
  change insert (o.toZFSet) (o.toZFSet)∈γ.val at hs
  rw [←Ordinal.toZFSet_add_one] at hs
  have ht := ZFSet.rank_lt_of_mem hs
  simpa only [Ordinal.rank_toZFSet,Order.succ_eq_add_one] using ht

theorem rank_ordered_pair_lt {α : Ordinal.{u}} (h : ∀ o<α, Order.succ o<α)
    {x y : ZFSet.{u}} (hx : x.rank<α) (hy : y.rank<α) : (ZFSet.pair x y).rank<α := by
  rw [ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,ZFSet.rank_pair]
  exact max_lt_iff.2 ⟨h _ (h _ hx),h _ (max_lt_iff.2 ⟨h _ hx,h _ hy⟩)⟩

include M in
theorem scope_set_rank_le {Ω γ p : T} (hΩ : Ω.val=ωSet) (hΩγ : Ω.val∈γ.val)
    (hc : Cardinal C γ) (hp : p.val⊆tupleScope γ.val) : p.val.rank≤γ.val.rank := by
  apply ZFSet.rank_le_iff.2
  intro z hz
  have h := hp hz
  simp only [tupleScope] at h
  obtain ⟨a,ha,u,hu,rfl⟩ := ZFSet.mem_prod.1 h
  obtain ⟨n,hn,v,hv,rfl⟩ := ZFSet.mem_prod.1 hu
  obtain ⟨i,hi,w,hw,rfl⟩ := ZFSet.mem_prod.1 hv
  obtain ⟨d,hd,b,hb,rfl⟩ := ZFSet.mem_prod.1 hw
  have hs := scope_rank_succ_closed M hΩ hΩγ hc
  exact rank_ordered_pair_lt hs (ZFSet.rank_lt_of_mem ha)
    (rank_ordered_pair_lt hs (ZFSet.rank_lt_of_mem hn)
      (rank_ordered_pair_lt hs (ZFSet.rank_lt_of_mem hi)
        (rank_ordered_pair_lt hs (ZFSet.rank_lt_of_mem hd) (ZFSet.rank_lt_of_mem hb))))

theorem actual_conditions_in_rank_K {Ω K A L R Q : T} (hΩ : Ω.val=ωSet)
    (hK : Inaccessible C Ω K) (hS : StageData C Ω K A L R)
    (hQ : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R) :
    ∃ V : T, KYGroundModel.InternalHierarchy.Stage C K V ∧ Q.val⊆V.val := by
  obtain ⟨V,hV⟩ := KYGroundModel.InternalHierarchy.exists_hierarchy_stage C M K hK.2.1.1.1
  refine ⟨V,hV,?_⟩
  intro z hz
  let p : T := ⟨z,C.transitive hz Q.property⟩
  obtain ⟨γ,hγ,hΩγ,hγc,hp⟩ := native_condition_bounded_scope M hΩ hK hS ((hQ p).1 hz)
  exact (hV p).2 ((scope_set_rank_le M hΩ hΩγ hγc hp).trans_lt (ZFSet.rank_lt_of_mem hγ))

#print axioms actual_conditions_in_rank_K

end KYGroundModel.PriorEastonSize
