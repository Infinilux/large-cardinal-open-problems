import KYPriorEastonFiniteJoin
import KYGroundOrdinalPacking

set_option maxHeartbeats 400000
set_option Elab.async false

namespace KYGroundModel.PriorEastonFiniteJoin
open KYForcingNames GroundDischarge PriorEastonConditions
open scoped Classical
universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

include M in
theorem actual_local_join (Ω α D E I J β₁ β₂ : T)
    (hΩ : Ω.val=KYFinalRank.ωSet) (hΩα : Ω.val∈α.val)
    (hα : PriorEastonStages.Cardinal C α) (hβ₁ : β₁.val∈α.val) (hβ₂ : β₂.val∈α.val)
    (hI : InjectiveGraph C I D β₁) (hJ : InjectiveGraph C J E β₂) :
    ∃ Γ F : T, Γ.val∈α.val ∧ InjectiveGraph C F (union C M D E) Γ := by
  have hβ : ∃ β : T, β.val∈α.val ∧ β₁.val ⊆ β.val ∧ β₂.val ⊆ β.val := by
    rcases ZFSet.IsOrdinal.mem_trichotomous (hα.1.mem hβ₁) (hα.1.mem hβ₂) with h | h | h
    · exact ⟨β₂,hβ₂,(fun _ hx => (hα.1.mem hβ₂).isTransitive.mem_trans hx h),fun _ hx => hx⟩
    · exact ⟨β₂,hβ₂,fun _ hx => h ▸ hx,fun _ hx => hx⟩
    · exact ⟨β₁,hβ₁,(fun _ hx => hx),fun _ hx => (hα.1.mem hβ₁).isTransitive.mem_trans hx h⟩
  obtain ⟨β,hβα,hβ₁',hβ₂'⟩ := hβ
  obtain ⟨Γ,Pack,hΓ,hp⟩ := GroundOrdinalPacking.admitted_two_pack C (M:=M) Ω α β hΩ hΩα hα hβα
  obtain ⟨F,hF⟩ := local_injection_join C (M:=M) D E I J β₁ β₂ β Γ Pack hβ₁' hβ₂'
    hp.fn hp.injective hI hJ
  exact ⟨Γ,F,hΓ,hF⟩

include M in
theorem merge_compatible {Ω K A L Bit R p q : T}
    (hΩ : Ω.val=KYFinalRank.ωSet) (hS : KYGroundModel.PriorEastonAssembly.StageData C Ω K A L R)
    (hP : Condition C p A Ω L Bit R) (hQ : Condition C q A Ω L Bit R)
    (hCompat : Compatible C p q) :
    ∃ r : T, Condition C r A Ω L Bit R ∧ r.val=p.val∪q.val :=
  merge_with_local_join C (M:=M) hΩ hS hP hQ hCompat
    (fun α D E I J β₁ β₂ hΩα hα hβ₁ hβ₂ hI hJ =>
      actual_local_join C (M:=M) Ω α D E I J β₁ β₂ hΩ hΩα hα hβ₁ hβ₂ hI hJ)

#print axioms merge_compatible

end KYGroundModel.PriorEastonFiniteJoin
