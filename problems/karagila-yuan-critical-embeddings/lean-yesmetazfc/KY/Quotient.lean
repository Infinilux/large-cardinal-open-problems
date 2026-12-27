import KY.Foundation

/-! Critical point and set-likeness before collapse. The order-theoretic
formulation of the critical point works for a raw quotient. -/
namespace KY
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {κ U : M.Domain}
def SetLike (κ U : M.Domain) : Prop :=
  ∀ f : Nu_rep_m I κ, ∃ S, ∀ g : Nu_rep_m I κ, Nu_mem_d I U g f →
    ∃ h : Nu_rep_m I κ, M.mem h.graph S ∧ Nu_eq_d I U g h

theorem setLike (ul : FilterZF.Maximal_d (ℳ := M) κ U) : SetLike Z κ U := by
  intro f
  obtainₛ R, hr := ⟪ranₛ(f.graph)⟫ via f.function, f.domain
  obtainₛ T, ht := ⟪⋃R⟫
  -- Use any fixed value outside the large set, e.g. κ.
  obtainₛ K, hk := ⟪{κ}⟫
  obtainₛ B, hb := ⟪{T,K}⟫
  obtainₛ V, hv := ⟪⋃B⟫
  have kv := (hv κ).mpr ⟨K,(hb K).mpr (.inr rfl),(hk κ).mpr rfl⟩
  obtainₛ P, hp := ⟪κ × V⟫ using I
  obtainₛ S, hs := ⟪𝒫(P)⟫
  refine ⟨S,fun g pred => ?_⟩
  obtain ⟨A,ha,point⟩ := pred
  obtainₛ (point) H, hH, graph := ⟪i ∈ κ ↦ x ∈ V |
    (i ∈ A ∧ Rd_entry_d(i,x,⌜g.graph⌝ₛ)) ∨ (i ∉ A ∧ x = κ)⟫ using I
  case value =>
    intro i _
    by_cases h : M.mem i A
    · obtain ⟨x,y,gx,fy,xy⟩ := point i h
      have xt := (ht x).mpr ⟨y,(hr y).mpr ⟨i,fy⟩,xy⟩
      refine ⟨x,(hv x).mpr ⟨T,(hb T).mpr (.inl rfl),xt⟩,.inl ⟨h,gx⟩,fun z hz => ?_⟩
      exact g.function.2 i x z gx (hz.resolve_right (fun k => k.1 h)).2
    · exact ⟨κ,kv,.inr ⟨h,rfl⟩,fun _ hz => (hz.resolve_left (fun k => h k.1)).2.symm⟩
  refine ⟨⟨H,hH.1,hH.2.1⟩,(hs H).mpr ?_,A,ha,fun i hi => ?_⟩
  · intro p ph
    obtain ⟨a,b,ab⟩ := hH.1.1 p ph
    have pair : M.PairMember I a b H := ⟨p,ab,ph⟩
    exact (hp p).mpr ⟨a,hH.input_mem_of_pairMember pair,b,hH.output_mem_of_pairMember pair,ab⟩
  · obtain ⟨x,_,gx,_,_⟩ := point i hi
    exact ⟨x,x,gx,(graph i x).mpr ⟨ul.1.1 A ha i hi,.inl ⟨hi,gx⟩⟩,rfl⟩

variable (ul : FilterZF.Maximal_d (ℳ := M) κ U)
local_alias "N" => nu_structure_l (kp_pair_l (ZF.modelsKP Z)) (And.left ul) Z

def RawCritical : Prop :=
  (∀ α, M.mem α κ → ∀ q, Nu_image_d I ul.1 α q →
    ∀ p, (N).mem p q ↔ ∃ x, M.mem x α ∧ Nu_image_d I ul.1 x p) ∧
  ∃ s : (N).Domain, (∀ p, (N).mem p s ↔ ∃ x, M.mem x κ ∧ Nu_image_d I ul.1 x p) ∧
    ∀ q, Nu_image_d I ul.1 κ q → (N).mem s q ∧ ¬ ∃ x, M.mem x κ ∧ Nu_image_d I ul.1 x s

theorem critical (ord : M.IsOrdinal κ) (np : Ed_nonprincipal_d U)
    (cc : Ed_complete_d κ κ U) (norm : Nm_normal_d κ U) : RawCritical Z ul := by
  constructor
  · intro α hα q hq p
    obtain ⟨d,hd,gr⟩ := fn0_identity_l (ZF.modelsKP Z) α
    have inj : M.IsSetInjectionFromTo I d α α :=
      ⟨fn0_function_l (ZF.modelsKP Z) hd,
        fun x y z xz yz => ((gr x z).mp xz).2.trans ((gr y z).mp yz).2.symm⟩
    exact nu_small_pred_l Z ul cc hα inj hq p
  · obtain ⟨f,hf⟩ := nu_identity_exists_l Z κ
    let s := nu_class_l I ul.1 f
    have seed := nu_identity_seed_l Z ord ul np cc norm hf
    refine ⟨s,seed,fun q hq => ⟨?_,fun h => ?_⟩⟩
    · obtain ⟨c,hc,rfl⟩ := hq
      exact show Nu_mem_d I U f c from
        ⟨κ,ul.1.2.1,fun x hx => ⟨x,κ,hf x hx,hc x hx,hx⟩⟩
    · obtain ⟨x,hx,xs⟩ := h
      have ss := (seed s).mpr ⟨x,hx,xs⟩
      exact KP.mem_irrefl_d (ZF.modelsKP Z) x ((nu_image_member_l I ul.1 ul.2.1 xs xs).mp ss)

def RawElementary : Prop :=
  (∀ x, ∃ q, Nu_image_d I ul.1 x q) ∧
  (∀ x y p q, Nu_image_d I ul.1 x p → Nu_image_d I ul.1 y q → (p = q ↔ x = y)) ∧
  ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env M n) (η : Env (N) n),
    (∀ i, Nu_image_d I ul.1 (ρ.bound i) (η.bound i)) →
    (Formula.satisfies η φ ↔ Formula.satisfies ρ φ)

theorem elementary (mc : ModChoice Z κ (fun A => M.mem A U)) : RawElementary Z ul :=
  ⟨nu_image_total_l I ul.1 Z,fun _ _ _ _ => nu_image_eq_l I ul.1 ul.2.1,
    fun φ => ky_project_elementary Z ul mc φ⟩

/-- All conclusions refer to the same measure. -/
structure Ultrapower (κ U : M.Domain) : Prop where
  measure : Nm_measure_d κ U
  choice : ModChoice Z κ (fun A => M.mem A U)
  elementary : RawElementary Z measure.ultra
  critical : RawCritical Z measure.ultra
  zf : (nu_structure_l I measure.ultra.1 Z).Models ZF
  wf : InternalWF Z κ U
  bounded : SetLike Z κ U

theorem ultrapower {ω J : M.Domain} (hw : M.IsOmega ω)
    (lift : Restrictions Z ω κ J) (lay : Layers ω) :
    ∃ U, Ultrapower Z κ U ∧ Measurable_d I κ := by
  obtain ⟨U,hU,m,hω,o⟩ := derive Z hw lift
  have mc : ModChoice Z κ (fun A => M.mem A U) := modChoice Z m.ultra (m.complete ω hω) lay
  have card := ed_cardinal_l I Z o m.ultra m.nonprincipal m.complete
  exact ⟨U,⟨m,mc,elementary Z m.ultra mc,critical Z m.ultra o m.nonprincipal m.complete m.normal,
    ky_models_zf Z m.ultra mc,wellFounded Z hw lift hU,setLike Z m.ultra⟩,
    card,ω,U,hw,hω,m.ultra,m.nonprincipal,m.complete⟩
end KY
