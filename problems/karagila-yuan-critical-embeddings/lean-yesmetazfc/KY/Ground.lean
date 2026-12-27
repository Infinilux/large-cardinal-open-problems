import YesMetaZFC.Model.SetTheory.ProjectCompleteness
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.SetTheory.InnerModel.MeasurableClass

/-! The proof-theoretic starting point. No standardness or transitive
collapse of the countable structure is used anywhere in this module. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project FirstOrderSemantics InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

noncomputable def measurableSentence : Sentence :=
  ⟨.existsE (measurable_m (𝒞 := kpair_convention_l) .newest), by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩

def Source : SetTheory.Theory := fun s => ZFC s ∨ s = measurableSentence

theorem sourceIff : M.Models Source ↔
    ∃ C : M.Models ZFC, ∃ κ, Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ := by
  have read (C : M.Models ZFC) (f : Nat → M.Domain) :
      Formula.satisfies (⟨Fin.elim0, f⟩ : Env M 0) measurableSentence.formula ↔
        ∃ κ, Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ := by
    simp only [measurableSentence, Formula.satisfies_exists_iff,
      measurable_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C.1,
      Definitional.Term.eval_newest]
  constructor
  · intro h
    let C : M.Models ZFC := ⟨h.1, fun s hs => h.2 s (.inl hs)⟩
    obtain ⟨a⟩ := M.nonempty
    exact ⟨C,(read C (fun _ => a)).mp (h.2 _ (.inr rfl) _)⟩
  · rintro ⟨C, m⟩
    refine ⟨C.1,fun s hs => ?_⟩
    rcases hs with hs | rfl
    · exact C.2 _ hs
    · exact fun f => (read C f).mpr m

theorem countableModel {T : SetTheory.Theory} (ext : T Axioms.extensionality)
    (con : Consistent T) :
    ∃ N : Structure.{0}, N.Models T ∧ ∃ e : Nat → N.Domain, Function.Surjective e := by
  obtain ⟨A,hA⟩ := (Logic.FirstOrder.Completeness.consistent_iff_exists_model
    (Automation.SyntaxNatCoding.schedule pure_symbols_l)).mp con
  have h := extensional_iff_l.mp (hA _ ⟨_,ext,rfl⟩)
  let L := reduct A
  obtain ⟨a⟩ := L.nonempty
  obtain ⟨N,_,tr,_,_,e,he⟩ :=
    countable_env_l L h (⟨Fin.elim0,fun _ => a⟩ : Env L 0)
  exact ⟨N,(tr T).mpr ((models_iff h T).mp hA),e,he⟩

theorem countableSource (con : Consistent Source) :
    ∃ (N : Structure.{0}) (C : N.Models ZFC) (κ : N.Domain),
      Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ ∧
      ∃ e : Nat → N.Domain, Function.Surjective e := by
  obtain ⟨N,hN,enum⟩ := countableModel (.inl (.zf .extensionality)) con
  obtain ⟨C,κ,m⟩ := sourceIff.mp hN
  exact ⟨N,C,κ,m,enum⟩
end KY
