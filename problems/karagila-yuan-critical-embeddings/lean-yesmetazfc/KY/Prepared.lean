import KY.Jensen

/-! A change of model suffices for the preparation stage. No forcing
preservation claim for the original universe is made or required. -/
namespace KY
open YesMetaZFC YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) {κ : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)
set_predicate PreparedWitness / preparedCode[𝒞] () bound in M using J :=
  ⟪∃ ω κ U P θ, Formula.satisfies_isOmega_iff(ω) ∧ ω ∈ κ ∧
    Formula.satisfies_isOrdinal_iff(κ) ∧ nm_measure_sat_l(κ,U) ∧
    Formula.satisfies_isPowerSet_iff(P,κ) ∧ Hartogs_d(θ,κ) ∧
    Formula.satisfies_equinumerous_iff(P,θ)⟫
end

noncomputable def preparedSentence : Sentence :=
  ⟨preparedCode kpair_convention_l,preparedCode_freeClosed _⟩

def Prepared : SetTheory.Theory := fun s => ZFC s ∨ s = preparedSentence

theorem preparedIff : M.Models Prepared ↔
    ∃ c : M.Models ZFC, PreparedWitness (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))) := by
  have read (c : M.Models ZFC) (f : Nat → M.Domain) :
      Formula.satisfies (⟨Fin.elim0,f⟩ : Env M 0) preparedSentence.formula ↔
      PreparedWitness (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l c))) :=
    preparedCode_sat_l _ c.1 _
  constructor
  · intro h
    let c : M.Models ZFC := ⟨h.1,fun s hs => h.2 s (.inl hs)⟩
    obtain ⟨a⟩ := M.nonempty
    exact ⟨c,(read c (fun _ => a)).mp (h.2 _ (.inr rfl) _)⟩
  · rintro ⟨c,h⟩
    refine ⟨c.1,fun s hs => ?_⟩
    rcases hs with hs | rfl
    · exact c.2 _ hs
    · exact fun f => (read c f).mpr h

/-- Normalization is performed inside the predicate model, at the
same cardinal at which the power set was counted. -/
theorem prepareOnPredicate (C : M.Models ZFC) {F : M.Domain}
    (m : Measurable_d I κ)
    (pred : ∀ x, M.mem x F → M.MemberSubset x κ)
    (all : ∀ x, Ja_member_d F x) : M.Models Prepared := by
  obtain ⟨U,ul,np,cc,no⟩ := measurable_normal_l I (ZFC.models_zfdc_l C) m
  obtain ⟨ω,_,hw,wk,_⟩ := m.2
  have inf : M.IsInfiniteCardinal I ω κ :=
    ⟨m.1,ZF.exists_inclusionInjection Z I (m.1.1.transitive ω wk)⟩
  obtainₛ P,hP := ⟪𝒫(κ)⟫
  obtain ⟨θ,hθ⟩ := ZF.exists_hartogsNumber Z I κ
  exact preparedIff.mpr ⟨C,ω,κ,U,P,θ,hw,wk,m.1.1,⟨ul,np,cc,no⟩,hP,hθ,
    predicatePower Z C hw inf pred all hP hθ⟩

/-- A ZF model with a measurable yields a transitive inner ZFC model
with a normal measure and local GCH. The inner ordinal projects to
the original κ. No countable transitive model is required. -/
theorem prepareInner (m : Measurable_d I κ) :
    ∃ U, (ja_model_l Z U).Models Prepared ∧
    ∃ d : (ja_model_l Z U).Domain, d.val = κ ∧
      Measurable_d (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z U))) d := by
  obtain ⟨card,ω,U,hw,wk,ul,np,cc⟩ := m
  let L := ja_model_l Z U
  let d : L.Domain := ⟨κ,ja_member_ordinal_l Z U card.1⟩
  obtain ⟨u,cut⟩ := traceExists Z (U := U) d
  have meas := traceMeasurable Z card hw wk ul np cc u cut
  have all := tracedUniverse Z ul.1.1 d u rfl cut
  have pred : ∀ x, L.mem x u → L.MemberSubset x d := fun x h => ((cut x).mp h).1
  exact ⟨U,prepareOnPredicate (ja_model_zf_l Z U) (ja_model_zfc_l Z U) meas pred all,
    d,rfl,meas⟩

theorem prepareSource (src : M.Models Source) :
    ∃ N : Structure.{u}, N.Models Prepared := by
  obtain ⟨C,_,m⟩ := sourceIff.mp src
  obtain ⟨_,h,_⟩ := prepareInner (ZFC.models_zf_l C) m
  exact ⟨_,h⟩

theorem forgetPreparation (h : M.Models Prepared) : M.Models Source := by
  obtain ⟨C,ω,k,u,_,_,hw,wk,ok,μ,_⟩ := preparedIff.mp h
  have z := ZFC.models_zf_l C
  exact sourceIff.mpr ⟨C,k,ed_cardinal_l _ z ok μ.ultra μ.nonprincipal μ.complete,
    ω,u,hw,wk,μ.ultra,μ.nonprincipal,μ.complete⟩

theorem preparation (con : Consistent Source) : Consistent Prepared := by
  obtain ⟨_,C,k,m,_⟩ := countableSource con
  obtain ⟨_,h⟩ := prepareSource (sourceIff.mpr ⟨C,k,m⟩)
  exact FirstOrderSemantics.consistent_l h

theorem countablePrepared (con : Consistent Source) :
    ∃ N : Structure.{0}, N.Models Prepared ∧ ∃ e : Nat → N.Domain, Function.Surjective e :=
  countableModel (.inl (.zf .extensionality)) (preparation con)

theorem preparedEquiconsistent : Consistent Prepared ↔ Consistent Source := by
  refine ⟨fun con => ?_,preparation⟩
  obtain ⟨_,h,_⟩ := countableModel (T := Prepared) (.inl (.zf .extensionality)) con
  exact FirstOrderSemantics.consistent_l (forgetPreparation h)
end KY
