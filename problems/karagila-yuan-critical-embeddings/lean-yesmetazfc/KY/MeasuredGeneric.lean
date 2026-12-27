import KY.LiftGeneric
import KY.Quotient
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureNormalization

/-! Joint generic existence and an elementary lift for any internally
κ-cc order of a countable measurable model. The morphism is the
constant-graph diagonal of the ground model's actual normal ultrapower. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project Model.Forcing Model.Forcing.Internal
universe u v w

open InnerModel LargeCardinal Guarded

variable {M : Structure.{u}} (C : M.Models ZFC) {κ U : M.Domain}
    (m : Nm_measure_d κ U)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable abbrev ultrapowerGround (C : M.Models ZFC) (m : Nm_measure_d κ U) :=
  nu_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) m.ultra.1 (ZFC.models_zf_l C)

local_alias "N" => ultrapowerGround C m
local_alias "D" => nu_models_zfc_l C (Nm_measure_d.ultra m)

noncomputable def diag (a : M.Domain) : (N).Domain :=
  Classical.choose (nu_image_total_l I m.ultra.1 Z a)

theorem diagSpec (a : M.Domain) : Nu_image_d I m.ultra.1 a (diag C m a) :=
  Classical.choose_spec (nu_image_total_l I m.ultra.1 Z a)

theorem diagElementary : Pe_d (M := M) (N := N) (diag C m) := by
  intro n φ fc ρ
  exact (nu_project_elementary_l C m.ultra φ fc ρ
    (image_env_l (M := M) (N := N) (diag C m) ρ) (fun i => diagSpec C m (ρ.bound i))).symm

theorem countableUltra (e : Nat → M.Domain) (he : Function.Surjective e) :
    ∃ d : Nat → (N).Domain, Function.Surjective d := by
  classical
  have inv (f g : Nu_rep_m I κ) (same : f.graph = g.graph) : f = g := by
    cases f
    cases g
    exact (by cases same; rfl)
  obtain ⟨a⟩ := M.nonempty
  obtain ⟨r,_⟩ := nu_const_exists_l I Z (κ := κ) a
  have pick (i : Nat) : ∃ f : Nu_rep_m I κ, ∀ g : Nu_rep_m I κ, e i = g.graph → f = g := by
    by_cases h : ∃ f : Nu_rep_m I κ, e i = f.graph
    · obtain ⟨f,hf⟩ := h
      exact ⟨f,fun g hg => inv _ _ (hf.symm.trans hg)⟩
    · exact ⟨r,fun g hg => (h ⟨g,hg⟩).elim⟩
  obtain ⟨choose,spec⟩ := Classical.axiomOfChoice pick
  refine ⟨fun i => nu_class_l I m.ultra.1 (choose i),fun x => ?_⟩
  refine Quotient.inductionOn x (fun f => ?_)
  obtain ⟨i,hi⟩ := he f.graph
  exact ⟨i,congrArg (nu_class_l I m.ultra.1) (spec i f hi)⟩

theorem oldAntichains {P : Order M} (cc : P.ChainCondition Z κ) :
    P.NoNewOnAntichains (N := N) (diag C m) := by
  intro A anti b hb
  obtain ⟨μ,lt,f,inj⟩ := cc A anti
  obtain ⟨a,ha,im⟩ := (nu_small_pred_l Z m.ultra m.complete lt inj (diagSpec C m A) b).mp hb
  exact ⟨a,ha,(nu_image_eq_l I m.ultra.1 m.ultra.2.1 (diagSpec C m a) im).mpr rfl⟩

/-- Quantification over all admissible names is allowed to change in
the target. Every lift below acts by [t] ↦ [j(t)]. -/
def JointGeneric (P : Order M) (p : P.Pos) : Prop :=
  let j := diag C m
  ∃ G H, Generic_d M P.B P.R P.z G ∧
    Generic_d (N) (j P.B) (j P.R) (j P.z) H ∧ G p.val ∧
    ∃ a : ∀ t, G t → H (j t), ∀ (K : Guard) (A : Pool K P),
      Pe_d (M := model A G) (N := model (imagePool C D j (diagElementary C m) A) H)
        (lift C D j (diagElementary C m) A a)

theorem measuredGeneric (e : Nat → M.Domain) (he : Function.Surjective e)
    {P : Order M} (cc : P.ChainCondition Z κ) (p : P.Pos) :
    JointGeneric C m P p := by
  let j := diag C m
  have el : Pe_d (M := M) (N := N) j := diagElementary C m
  let Q := imageOrder C D j el P
  have jp : (N).mem (j p.val) (j P.B) := (em_member_l j el _ _).mp p.property.1
  have nz : j p.val ≠ j P.z := fun eq => p.property.2 (el.injective_l C.1 D.1 eq)
  obtain ⟨d,hd⟩ := countableUltra C m e he
  obtain ⟨H,h,hp⟩ := Q.through d hd ⟨j p.val,jp,nz⟩
  have g := Order.pullGeneric C D j el P (oldAntichains C m cc) h (p := p.val) hp
  exact ⟨_,H,g,h,hp,fun _ ht => ht,fun _ A =>
    elementaryLift C D j el A (fun _ ht => ht) g h⟩

/-- No generic filter, normal measure, model, or external well-foundedness
is an input. The chain condition is relative to the resulting ground. -/
theorem liftsFromCon (con : Consistent Source) :
    ∃ (L : Structure.{0}) (c : L.Models ZFC) (k u : L.Domain) (μ : Nm_measure_d k u),
      Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))) k ∧
      (∃ e : Nat → L.Domain, Function.Surjective e) ∧
      RawCritical (ZFC.models_zf_l c) μ.ultra ∧
      ∀ P : Order L, P.ChainCondition (ZFC.models_zf_l c) k →
        ∀ p : P.Pos, JointGeneric c μ P p := by
  obtain ⟨L,c,k,h,e,he⟩ := countableSource con
  obtain ⟨u,ul,np,cc,norm⟩ := measurable_normal_l _ (ZFC.models_zfdc_l c) h
  let μ : Nm_measure_d k u := ⟨ul,np,cc,norm⟩
  exact ⟨L,c,k,u,μ,h,⟨e,he⟩,critical (ZFC.models_zf_l c) ul h.1.1 np cc norm,
    fun _ chain => measuredGeneric c μ e he chain⟩
end KY
