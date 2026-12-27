import KYActualPriorFactor
import KYPriorProductGeneric

set_option maxHeartbeats 800000
set_option Elab.async false

/-! Apply proper-ground product genericity to the verified actual ordered
factor. Only the external source filter and a supplied prior-owned target
high generic remain inputs; no advertised existence assertion. -/
namespace KYGroundModel.PriorEastonTransport
open GroundDischarge
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorEastonStages (Regular)
open KYGroundModel.PriorEastonAssembly (StageData bits)
open KYGroundModel.PriorEastonConditions (Condition)
open KYGroundModel.PriorEastonForcingCodes (Typed code code_mem ExternalF)
open KYGroundModel.PriorProductGeneric (actual_prior_product_externalF)
open KaragilaYuan.GroundUltrapower.Actual.GroundConditionCut (StageBelow)
open Set
open scoped Classical
universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "Jg" => j M AC hΩ hΩK hU

theorem actual_source_condition_stage_below {A L R Q : GroundType C}
    (hS : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    (p : Typed Q.val) (x : ZFSet.{u}) (hx : x ∈ code p) :
    StageBelow K.val x := by
  let p₀ : GroundType C := ⟨code p,C.transitive (code_mem p) Q.property⟩
  have hp : Condition C p₀ A Ω L (bits C M) R := (hQ p₀).1 (code_mem p)
  obtain ⟨a,n,i,d,b,he,ha,_,_⟩ := hp.valid ⟨x,C.transitive hx p₀.property⟩ hx
  exact ⟨a.val,((hS.active a).1 ha).1,ZFSet.pair n.val (ZFSet.pair i.val (ZFSet.pair d.val b.val)),he⟩

theorem actual_high_condition_not_stage_below (hK : K.val.IsOrdinal) (Q : GroundType C)
    (t : Typed (actualHighPool M AC hΩ hΩK hU hK Q).val) (x : ZFSet.{u}) (hx : x ∈ code t) :
    ¬ StageBelow K.val x := by
  rintro ⟨a,ha,r,he⟩
  have hc := ((actualHighPool_spec M AC hΩ hΩK hU hK Q _).1 (code_mem t)).2
  obtain ⟨b,s,hb,he'⟩ := hc x hx
  have e := (ZFSet.pair_inj.1 (he.symm.trans he')).1
  exact ZFSet.mem_asymm ha (e.symm ▸ hb)

/-- The actual head and actual high tail produce an actual generic for
j(Q), with exact union and inverse restriction on the same order
isomorphism. No separate split or element-code compatibility hypothesis. -/
theorem actual_native_product_externalF (hK : Regular C K) {A L R Q : GroundType C}
    (hS : StageData C Ω K A L R)
    (hQ : ∀ p : GroundType C, p.val ∈ Q.val ↔ Condition C p A Ω L (bits C M) R)
    {F : Set (Typed Q.val)} {J : Set (Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val)}
    (gF : ExternalF C Q F)
    (gJ : ExternalF V₁ (actualHighPool M AC hΩ hΩK hU hK.1.1 Q) J)
    (S : GroundType C) (hCode : ∀ t : Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val,
      code t ∈ S.val ↔ t ∈ J) :
    ∃ e : Typed Q.val × Typed (actualHighPool M AC hΩ hΩK hU hK.1.1 Q).val ≃o Typed (Jg Q).val,
      (∀ p t, code (e (p,t)) = code p ∪ code t) ∧
      (∀ x, code (e.symm x).1 = headRestriction K.val (code x) ∧
        code (e.symm x).2 = highRestriction K.val (code x)) ∧
      ExternalF V₁ (Jg Q) (e '' (F ×ˢ J)) := by
  obtain ⟨e,hu,hr⟩ := actual_prior_factor M AC hΩ hΩK hU hK hS hQ
  let κt := literalIndexInTarget M AC hΩ hΩK hU hK.1.1
  refine ⟨e,hu,hr,?_⟩
  exact actual_prior_product_externalF M AC hΩ hΩK hU Q
    (actualHighPool M AC hΩ hΩK hU hK.1.1 Q) (Jg Q) κt e hu
    (fun p => original_condition_code_fixed M AC hΩ hΩK hU hK hS
      ⟨code p,C.transitive (code_mem p) Q.property⟩ ((hQ _).1 (code_mem p)))
    (actual_source_condition_stage_below M hS hQ)
    (actual_high_condition_not_stage_below M AC hΩ hΩK hU hK.1.1 Q)
    gF gJ S hCode

#print axioms actual_native_product_externalF
end KYGroundModel.PriorEastonTransport
