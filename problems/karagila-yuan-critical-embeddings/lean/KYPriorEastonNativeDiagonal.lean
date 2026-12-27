import KYPriorEastonFactoredPresentation
import KYPriorDiagonalAction

set_option maxHeartbeats 800000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option quotPrecheck false

/-! The diagonal homomorphism between the genuinely coded sparse-row groups.
Its root code is literally j of the source group code, and its product
action acts on the head and fixes the exact tail condition. -/
namespace KYGroundModel.PriorEastonPresentation
open KYForcingNames GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open KYGroundModel.PriorEastonGroup
open KYGroundModel.PriorEastonGroupAction
open KYGroundModel.PriorEastonForcingCodes
open KYGroundModel.PriorEastonStages
open KYGroundModel.PriorEastonTransport
open KYGroundModel.PriorEastonRowProduct
open KYGroundModel.PriorEastonAssembly (zero)
open KYGroundModel.ForcingTransfer (pullbackAction)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}

def rowMultiplyAt {n : ℕ} (r g h Zero A W L : Fin n) : Formula n :=
  Axioms.all (Axioms.equiv (.mem 0 r.succ)
    (productEntryAt g.succ h.succ Zero.succ A.succ W.succ L.succ 0))

theorem realize_rowMultiplyAt {n : ℕ} {M : GroundModelZF C} (r g h Zero A W L : Fin n) (η : Fin n → GroundType C) :
    realize GroundMem (rowMultiplyAt r g h Zero A W L) η ↔
      ∀ z : GroundType C, z.val∈(η r).val ↔ ProductEntry C (η g) (η h) (η Zero) (η A) (η W) (η L) z := by
  simp only [rowMultiplyAt,Axioms.realize_all,Axioms.realize_equiv,realize,realize_productEntryAt (M:=M)]
  rfl

variable (S : System C M) (X : PosetPool S)
variable (AC : GroundWellOrdering C) (hΩK : S.Ω.val∈S.K.val) {U : GroundType C}
variable (hU : NormalOn C S.K U) (hK : Regular C S.K)

local notation "V₁" => liftedGround M AC S.exactOmega hΩK hU
local notation "Z₁" => liftedZF M AC S.exactOmega hΩK hU
local notation "Δ" => j M AC S.exactOmega hΩK hU
local notation "S₁" => liftedSystem S X AC hΩK hU hK
local notation "X₁" => liftedPoset S X AC hΩK hU hK
local notation "HIGH" => actualHighPool M AC S.exactOmega hΩK hU hK.1.1 X.Q

theorem exists_groupImage (g : group S) :
    ∃ h : group S₁, (groupCode S₁ h).val=(Δ (groupCode S g)).val := by
  apply groupCode_surjective S₁
  exact (j_mem_j M AC S.exactOmega hΩK hU (groupCode S g) S.B).2 (groupCode_mem S g)

noncomputable def groupImage (g : group S) : group S₁ :=
  Classical.choose (exists_groupImage S X AC hΩK hU hK g)

theorem groupImage_code (g : group S) :
    groupCode S₁ (groupImage S X AC hΩK hU hK g)=Δ (groupCode S g) :=
  Subtype.ext (Classical.choose_spec (exists_groupImage S X AC hΩK hU hK g))

noncomputable def nativeGroupHom : group S →* group S₁ where
  toFun := groupImage S X AC hΩK hU hK
  map_one' := by
    apply groupCode_injective S₁
    change (groupCode S₁ (groupImage S X AC hΩK hU hK 1)).val = (groupCode S₁ 1).val
    rw [groupImage_code,groupCode_one,groupCode_one,lifted_zero]
  map_mul' := by
    intro g h
    apply groupCode_injective S₁
    change (groupCode S₁ (groupImage S X AC hΩK hU hK (g*h))).val =
      (groupCode S₁ (groupImage S X AC hΩK hU hK g * groupImage S X AC hΩK hU hK h)).val
    apply congrArg Subtype.val
    rw [groupImage_code]
    let ρ := ![groupCode S (g*h),groupCode S g,groupCode S h,zero C M,S.A,S.Ω,S.L]
    have hs := (realize_rowMultiplyAt (M:=M) 0 1 2 3 4 5 6 ρ).2 (groupCode_mul S g h)
    have ht := (j_elementary M AC S.exactOmega hΩK hU (rowMultiplyAt 0 1 2 3 4 5 6) ρ).2 hs
    have hJ : ∀ z : GroundType V₁, z.val∈(Δ (groupCode S (g*h))).val ↔
        ProductEntry (V₁) (Δ (groupCode S g)) (Δ (groupCode S h)) (Δ (zero C M))
          (Δ S.A) (Δ S.Ω) (Δ S.L) z :=
      (realize_rowMultiplyAt (M:=Z₁) 0 1 2 3 4 5 6 (fun i => Δ (ρ i))).1 ht
    have hg := groupImage_code S X AC hΩK hU hK g
    have hh := groupImage_code S X AC hΩK hU hK h
    rw [lifted_zero S AC hΩK hU,← hg,← hh] at hJ
    exact exact_set_unique (V₁) (fun z => (hJ z).trans (groupCode_mul S₁ _ _ z).symm)

theorem nativeGroupHom_code (g : group S) :
    groupCode S₁ (nativeGroupHom S X AC hΩK hU hK g)=Δ (groupCode S g) :=
  groupImage_code S X AC hΩK hU hK g

theorem nativeGroupHom_smul_product
    (e : Typed X.Q.val × Typed (HIGH).val ≃o Typed (X₁).Q.val)
    (hu : ∀ p t, code (e (p,t))=code p∪code t)
    (g : group S) (p : Typed X.Q.val) (t : Typed (HIGH).val) :
    letI := actualMulAction S X
    letI := actualMulAction S₁ X₁
    letI := pullbackAction (K:=group S₁) e
    (nativeGroupHom S X AC hΩK hU hK g) • (p,t)=(g • p,t) := by
  letI := actualMulAction S X
  letI := actualMulAction S₁ X₁
  letI := pullbackAction (K:=group S₁) e
  apply e.injective
  change e (e.symm (nativeAction S₁ X₁ (nativeGroupHom S X AC hΩK hU hK g) (e (p,t)))) =
    e (nativeAction S X g p,t)
  rw [e.apply_symm_apply]
  apply (nativeAction_iff S₁ X₁ _ _ _).2
  have hi := actual_factor_diagonal_image M AC S.exactOmega hΩK hU hK S.stages X.exactPool
    S.pool e hu (groupCode S g) (groupCode_mem S g) p (nativeAction S X g p) t (nativeAction_spec S X g p)
  rw [nativeGroupHom_code,← lifted_zero S AC hΩK hU]
  exact hi

#print axioms nativeGroupHom
#print axioms nativeGroupHom_smul_product

end KYGroundModel.PriorEastonPresentation
