import KYActualPosetCodes
import KYGroundCheckNames

/-! The explicit ambient and collapsed ground presentations satisfy the
full pure ZF axiom schema. The target statement uses the established
elementarity of the actual ground ultrapower, not a supplied ZF model. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Filter Set KYGroundModel KYGroundModel.GroundDischarge KYForcingNames
open KaragilaYuan.GroundUltrapower KaragilaYuan.InternalLos
open GroundConditions LiftedFactorization
open scoped Classical ZFSet

universe u
variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
  (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)

theorem ambient_ZF :
    KYGroundModel.ZFSyntax.WModelOfZF (fun x y : ZFSet.{u} ↦ x ∈ y) := by
  intro φ hφ
  cases hφ with
  | extensionality =>
    exact (KYGroundModel.Axioms.realize_axExtensionality _).mpr (fun a b h ↦ ZFSet.ext h)
  | foundation =>
    apply (KYGroundModel.Axioms.realize_axFoundation _).mpr
    rintro a ⟨x,hxa⟩
    have ha : a ≠ ∅ := fun h ↦ ZFSet.notMem_empty x (h ▸ hxa)
    obtain ⟨y,hya,he⟩ := ZFSet.regularity a ha
    exact ⟨y,hya,fun z hz hza ↦ ZFSet.notMem_empty z (he ▸ ZFSet.mem_inter.mpr ⟨hza,hz⟩)⟩
  | empty =>
    exact (KYGroundModel.Axioms.realize_axEmpty _).mpr ⟨∅,ZFSet.notMem_empty⟩
  | pairing =>
    exact (KYGroundModel.Axioms.realize_axPairing _).mpr
      (fun a b ↦ ⟨{a,b},fun _ ↦ ZFSet.mem_pair⟩)
  | union =>
    exact (KYGroundModel.Axioms.realize_axUnion _).mpr
      (fun a ↦ ⟨ZFSet.sUnion a,fun _ ↦ ZFSet.mem_sUnion⟩)
  | power =>
    exact (PowerNames.Pure.realize_axPower _).mpr
      (fun a ↦ ⟨ZFSet.powerset a,fun _ ↦ ZFSet.mem_powerset⟩)
  | infinity =>
    exact (PowerNames.Pure.realize_axInfinity _).mpr ⟨ZFSet.omega,
      ⟨∅,ZFSet.omega_zero,ZFSet.notMem_empty⟩,
      fun x hx ↦ ⟨insert x x,ZFSet.omega_succ hx,fun _ ↦ ZFSet.mem_insert_iff⟩⟩
  | separation ψ =>
    apply (ZFSyntax.realize_allClose _ _).mpr
    intro ρ
    apply (ZFSyntax.realize_axSeparation _ ψ ρ).mpr
    intro a
    exact ⟨a.sep (fun x ↦ realize (fun s t : ZFSet.{u} ↦ s ∈ t) ψ (extend x ρ)),
      fun _ ↦ ZFSet.mem_sep⟩
  | replacement ψ =>
    exact (ZFSyntax.realize_allClose _ _).mpr (zf_replacement ψ)

theorem sourceGround_modelZF : GroundModelZF (SourceGround κ) := by
  intro φ hφ
  let f : GroundType (SourceGround κ) → ZFSet.{u} := Subtype.val
  have bij : Function.Bijective f := ⟨Subtype.val_injective,fun x ↦ ⟨⟨x,Set.mem_univ _⟩,rfl⟩⟩
  have he : (fun i : Fin 0 ↦ f (emptyEnv i)) = emptyEnv := funext (fun i ↦ Fin.elim0 i)
  have h := realize_of_bijective_mem_map (R := GroundMem) (S := fun a b : ZFSet.{u} ↦ a ∈ b) f bij (fun _ _ ↦ Iff.rfl) φ emptyEnv
  rw [he] at h
  exact h.mp (ambient_ZF φ hφ)

theorem liftedGround_modelZF : GroundModelZF (LiftedGround U hκ hc) := by
  intro φ hφ
  have h := (groundCollapse_elementary U hκ hc φ emptyEnv).mpr (ambient_ZF φ hφ)
  have he : (fun i : Fin 0 ↦ germInModel U hκ hc (Germ.const (emptyEnv i))) = emptyEnv :=
    funext (fun i ↦ Fin.elim0 i)
  rw [he] at h
  exact h

theorem source_condition_check_admitted (top p : GroundCondition κ) :
    (SourceGround κ).arena.admits (Name.check top (conditionCode p)) := by
  exact GroundCheck.arbitrary_checkName_admitted _ sourceGround_modelZF
    (CanonicalDecoder.rootCoding conditionCode conditionCode_injective sourceCarrier sourceTransitive
      (forcingCode κ) (Set.mem_univ _) (sourcePosetCodes (κ := κ)).complete)
    top (Set.mem_univ _)

theorem lifted_condition_check_admitted (top p : ConditionGerm U) :
    (LiftedGround U hκ hc).arena.admits (Name.check top (liftedConditionCode U hκ hc p)) := by
  let C := liftedPosetCodes U hκ hc
  exact GroundCheck.arbitrary_checkName_admitted _ (liftedGround_modelZF U hκ hc)
    (CanonicalDecoder.rootCoding _ (liftedConditionCode_injective U hκ hc) (liftedCarrier U hκ hc)
      (liftedTransitive U hκ hc) C.conditions.1 C.conditions.2 C.complete)
    top (⟨Germ.map conditionCode p,rfl⟩)

#print axioms ambient_ZF
#print axioms sourceGround_modelZF
#print axioms liftedGround_modelZF
#print axioms source_condition_check_admitted
#print axioms lifted_condition_check_admitted

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
