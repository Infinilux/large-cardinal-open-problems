import KYPriorEastonAssembly
import KYPriorOrdinalShift
import KYConcreteHighCoordinate

set_option maxHeartbeats 900000
set_option Elab.async false

/-! Non-Mahlo inaccessible stages are cofinal whenever inaccessible
stages are unbounded in the actual prior ground. The measured-cardinal
application can provide its ordinary internal Mahlo theorem. -/
namespace KYGroundModel.PriorActiveCofinality

open KYForcingNames GroundDischarge GroundHS GroundOrbit WBaseClosure
open KaragilaYuan.InternalLos
open PriorEastonStages PriorEastonAssembly
open scoped Classical
noncomputable section
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

include M in
theorem actual_tail_club {Ω B d : T} (hΩ : Ω.val=KYFinalRank.ωSet)
    (hB : Inaccessible C Ω B) (hd : d.val∈B.val) :
    ∃ S : T, Club C S B ∧ ∀ x : T, x.val∈S.val ↔ x.val∈B.val ∧ d.val∈x.val := by
  obtain ⟨S,hS⟩ := modelSep (n:=1) C M (.mem 1 0) (fun _ => d) B
  have read (x : T) : x.val∈S.val ↔ x.val∈B.val ∧ d.val∈x.val := hS x
  have hBo := hB.2.1.1.1
  have hs := PriorOrdinalShift.internal_cardinal_succ_closed C (M:=M) Ω B hΩ hB.1 hB.2.1.1
  refine ⟨S,⟨?_,?_,?_⟩,read⟩
  · intro x hx
    exact ((read ⟨x,C.transitive hx S.property⟩).mp hx).1
  · intro x hx
    rcases ZFSet.IsOrdinal.mem_trichotomous (hBo.mem hx) (hBo.mem hd) with h|h|h
    · let d' : T := ⟨insert d.val d.val,insert_ground C M d.property d.property⟩
      have hB' := hs d hd
      have hdd : d.val∈d'.val := ZFSet.mem_insert_iff.mpr (.inl rfl)
      exact ⟨d',(read d').mpr ⟨hB',hdd⟩,ZFSet.mem_insert_iff.mpr (.inr h),hB'⟩
    · let d' : T := ⟨insert d.val d.val,insert_ground C M d.property d.property⟩
      have hB' := hs d hd
      have hdd : d.val∈d'.val := ZFSet.mem_insert_iff.mpr (.inl rfl)
      exact ⟨d',(read d').mpr ⟨hB',hdd⟩,h.symm ▸ hdd,hB'⟩
    · let x' : T := ⟨insert x.val x.val,insert_ground C M x.property x.property⟩
      have hB' := hs x hx
      have hxx : x.val∈x'.val := ZFSet.mem_insert_iff.mpr (.inl rfl)
      exact ⟨x',(read x').mpr ⟨hB',ZFSet.mem_insert_iff.mpr (.inr h)⟩,hxx,hB'⟩
  · intro δ hδ ⟨hLim,hUB⟩
    obtain ⟨z,hz⟩ : ∃ z, z∈δ.val := by
      by_contra hn
      exact hLim.1 ((ZFSet.eq_empty _).mpr fun z hz => hn ⟨z,hz⟩)
    obtain ⟨y,hyS,_,hyδ⟩ := hUB ⟨z,C.transitive hz δ.property⟩ hz
    exact (read δ).mpr ⟨hδ,(hBo.mem hδ).mem_trans ((read y).mp hyS).2 hyδ⟩

include M in
/-- Starting with any inaccessible above β, the least one above β
cannot be Mahlo: its actual club tail above β would meet a smaller
inaccessible. This is all carried out in the prior model's own stage set. -/
theorem active_cofinal_from_inaccessible_unbounded {Ω K A L R : T}
    (hΩ : Ω.val=KYFinalRank.ωSet) (hK : K.val.IsOrdinal)
    (stages : StageData C Ω K A L R)
    (unbounded : ∀ b : T, b.val∈K.val → ∃ a : T,
      a.val∈K.val ∧ b.val∈a.val ∧ Inaccessible C Ω a) :
    KYFinalRank.UnboundedIn A.val K.val := by
  intro x hx
  let b : T := ⟨x,C.transitive hx K.property⟩
  let E : Set T := {a | a.val∈K.val ∧ b.val∈a.val ∧ Inaccessible C Ω a}
  have hE : E.Nonempty := unbounded b hx
  obtain ⟨a,ha,hmin⟩ := (InvImage.wf (fun x : T => x.val) ZFSet.mem_wf).has_min E hE
  have hn : ¬ Mahlo C Ω a := by
    intro hm
    obtain ⟨S,hClub,hRead⟩ := actual_tail_club C M hΩ ha.2.2 ha.2.1
    obtain ⟨c,hc,hi⟩ := hm.2 S hClub
    have hcA : c.val∈a.val := hClub.1 hc
    have hcB : b.val∈c.val := ((hRead c).mp hc).2
    exact hmin c ⟨hK.mem_trans hcA ha.1,hcB,hi⟩ hcA
  exact ⟨a.val,(stages.active a).mpr ⟨ha.1,ha.2.2,hn⟩,.inl ha.2.1⟩

include M in
theorem active_cofinal_from_internal_Mahlo {Ω K A L R : T}
    (hΩ : Ω.val=KYFinalRank.ωSet) (hK : Mahlo C Ω K) (stages : StageData C Ω K A L R) :
    KYFinalRank.UnboundedIn A.val K.val := by
  apply active_cofinal_from_inaccessible_unbounded C M hΩ hK.1.2.1.1.1 stages
  intro b hb
  obtain ⟨S,hClub,hRead⟩ := actual_tail_club C M hΩ hK.1 hb
  obtain ⟨a,ha,haI⟩ := hK.2 S hClub
  obtain ⟨haK,hba⟩ := (hRead a).mp ha
  exact ⟨a,haK,hba,haI⟩

#print axioms active_cofinal_from_internal_Mahlo

end
end KYGroundModel.PriorActiveCofinality
