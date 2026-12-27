import KYPriorEastonSourceSystem
import KYPriorOrdinalShift
import KYInternalHierarchy

set_option maxHeartbeats 650000
set_option Elab.async false

/-! Each actual native condition lies in an actual bounded tuple stratum,
with the same internal inaccessible K. The proof uses the condition's
Easton bound at K and the actual least larger cardinal. No ambient
cardinality of the prior ground is used. -/
namespace KYGroundModel.PriorEastonSize
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonConditions
open KYGroundModel.PriorEastonAssembly (StageData bits zero one)
open KYGroundModel.PriorOrdinalShift (internal_cardinal_succ_closed)
open KYGroundModel.GroundRelationRecursion (subsetsAt realize_subsetsAt)
open KYGroundModel.WBaseClosure (modelSep)
open KYFinalRank (ωSet mem_ωSet natSet)
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
local notation "T" => GroundType C

def tupleScope (γ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.prod γ (ZFSet.prod γ (ZFSet.prod γ (ZFSet.prod γ γ)))

def scopeGround (γ : T) : T :=
  ⟨tupleScope γ.val,tuple_bound C (M:=M) γ γ γ γ⟩

theorem tuple_mem_scope {γ a n i d b : ZFSet.{u}} :
    tuple a n i d b∈tupleScope γ ↔ a∈γ ∧ n∈γ ∧ i∈γ ∧ d∈γ ∧ b∈γ := by
  simp only [tupleScope,tuple,ZFSet.pair_mem_prod]

theorem scope_mono {γ δ : ZFSet.{u}} (h : γ⊆δ) : tupleScope γ⊆tupleScope δ := by
  intro z hz
  simp only [tupleScope] at hz ⊢
  obtain ⟨a,ha,u,hu,rfl⟩ := ZFSet.mem_prod.1 hz
  obtain ⟨n,hn,v,hv,rfl⟩ := ZFSet.mem_prod.1 hu
  obtain ⟨i,hi,w,hw,rfl⟩ := ZFSet.mem_prod.1 hv
  obtain ⟨d,hd,b,hb,rfl⟩ := ZFSet.mem_prod.1 hw
  exact ZFSet.pair_mem_prod.2 ⟨h ha,ZFSet.pair_mem_prod.2 ⟨h hn,
    ZFSet.pair_mem_prod.2 ⟨h hi,ZFSet.pair_mem_prod.2 ⟨h hd,h hb⟩⟩⟩⟩

theorem bits_in_omega {Ω : T} (hΩ : Ω.val=ωSet) : (bits C M).val⊆Ω.val := by
  intro z hz
  rcases ZFSet.mem_pair.1 hz with hz|hz
  · rw [hΩ,hz]
    exact (mem_ωSet _).2 ⟨0,natSet_zero.symm⟩
  · rw [hΩ,hz]
    have h1 : (one C M).val=natSet 1 := by
      rw [show (1 : ℕ)=0+1 from rfl,natSet_succ,natSet_zero]
      ext y
      simp [one]
    exact (mem_ωSet _).2 ⟨1,h1⟩

theorem native_condition_bounded_scope {Ω K A L R p : T}
    (hΩ : Ω.val=ωSet) (hK : Inaccessible C Ω K)
    (hS : StageData C Ω K A L R) (hP : Condition C p A Ω L (bits C M) R) :
    ∃ γ : T, γ.val∈K.val ∧ Ω.val∈γ.val ∧ Cardinal C γ ∧ p.val⊆tupleScope γ.val := by
  have hKo := hK.2.1.1.1
  have hcut : K.val∈R.val := (hS.cutoff K).2
    ⟨Or.inr rfl,Or.inr hK.1,hK.2.1⟩
  obtain ⟨β,hβ,hB⟩ := hP.support K hcut
  have hΩo := hKo.mem hK.1
  have hβo := hKo.mem hβ
  have hB' (a : T) (ha : a.val∈A.val)
      (hTail : ∃ t : T, ZFSet.pair a.val t.val∈p.val) : a.val∈β.val ∨ a=β :=
    hB a ha ((hS.active a).1 ha).1 hTail
  obtain ⟨b,hbK,hΩb,hβb⟩ : ∃ b : T, b.val∈K.val ∧
      (Ω.val∈b.val ∨ Ω=b) ∧ (β.val∈b.val ∨ β=b) := by
    rcases ZFSet.IsOrdinal.mem_trichotomous hΩo hβo with h|h|h
    · exact ⟨β,hβ,Or.inl h,Or.inr rfl⟩
    · exact ⟨β,hβ,Or.inr (Subtype.ext h),Or.inr rfl⟩
    · exact ⟨Ω,hK.1,Or.inr rfl,Or.inl h⟩
  obtain ⟨γ,hγ,_⟩ := successor_below C M K b hKo hK.2.2 hbK (hKo.mem hbK)
  have Ωγ : Ω.val∈γ.val := hΩb.elim
    (fun h => hγ.2.1.1.isTransitive.mem_trans h hγ.2.2.1) (fun e => e.symm ▸ hγ.2.2.1)
  have βγ : β.val∈γ.val := hβb.elim
    (fun h => hγ.2.1.1.isTransitive.mem_trans h hγ.2.2.1) (fun e => e.symm ▸ hγ.2.2.1)
  refine ⟨γ,hγ.1,Ωγ,hγ.2.1,?_⟩
  intro z hz
  let z' : T := ⟨z,C.transitive hz p.property⟩
  obtain ⟨a,n,i,d,c,he,ha,hn,hc,α,hLα,hi,hd⟩ := hP.valid z' hz
  let t : T := ⟨_,rawPair_ground C M n.property
    (rawPair_ground C M i.property (rawPair_ground C M d.property c.property))⟩
  have hTail : ZFSet.pair a.val t.val∈p.val := by
    change tuple a.val n.val i.val d.val c.val∈p.val
    rw [← he]
    exact hz
  have haγ := (hB' a ha ⟨t,hTail⟩).elim
    (fun h => hγ.2.1.1.isTransitive.mem_trans h βγ) (fun e => e.symm ▸ βγ)
  have hα := ((hS.successor a α).1 hLα).2
  have hle : α.val⊆γ.val := by
    rcases ZFSet.IsOrdinal.mem_trichotomous hα.2.1.1 hγ.2.1.1 with h|h|h
    · exact fun _ hx => hγ.2.1.1.isTransitive.mem_trans hx h
    · exact fun _ hx => h ▸ hx
    · exact (hα.2.2.2 γ h ⟨hγ.2.1,haγ⟩).elim
  change z'.val∈tupleScope γ.val
  rw [he,tuple_mem_scope]
  exact ⟨haγ,hγ.2.1.1.isTransitive.mem_trans hn Ωγ,hle hi,hle hd,
    hγ.2.1.1.isTransitive.mem_trans (bits_in_omega M hΩ hc) Ωγ⟩

include M in
theorem exists_scope_stratum (Q γ : T) :
    ∃ E : T, ∀ p : T, p.val∈E.val ↔ p.val∈Q.val ∧ p.val⊆tupleScope γ.val := by
  obtain ⟨E,hE⟩ := modelSep (n:=1) C M (subsetsAt 0 1) (fun _ => scopeGround M γ) Q
  exact ⟨E,fun p => (hE p).trans (and_congr Iff.rfl
    (realize_subsetsAt C 0 1 (extend p fun _ => scopeGround M γ)))⟩

theorem scope_strata_cover {Ω K A L R Q : T} (hΩ : Ω.val=ωSet) (hK : Inaccessible C Ω K)
    (hS : StageData C Ω K A L R)
    (hQ : ∀ p : T, p.val∈Q.val ↔ Condition C p A Ω L (bits C M) R) :
    ∀ p : T, p.val∈Q.val → ∃ γ E : T,
      γ.val∈K.val ∧ Ω.val∈γ.val ∧ Cardinal C γ ∧ p.val∈E.val ∧
        ∀ q : T, q.val∈E.val ↔ q.val∈Q.val ∧ q.val⊆tupleScope γ.val := by
  intro p hp
  obtain ⟨γ,hγ,hω,hc,hp'⟩ := native_condition_bounded_scope M hΩ hK hS ((hQ p).1 hp)
  obtain ⟨E,he⟩ := exists_scope_stratum M Q γ
  exact ⟨γ,E,hγ,hω,hc,(he p).2 ⟨hp,hp'⟩,he⟩

#print axioms native_condition_bounded_scope
#print axioms scope_strata_cover

end KYGroundModel.PriorEastonSize
