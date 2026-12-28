import KYOriginal33LeastFloor
import KYOriginalExactSystem
import KYPortableGroundUltraCertificate
import KYPortableInaccessibleReflection
import KYPortableChartCutAgreement
import KYPortableMeasureNormal

/-! A single inaccessible Cohen stage, strictly below the measured
ordinal. This is a small alternative symmetric system for Corollary 2.6,
not the paper's example of the first Cohen model. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundDischarge GroundHS
open InternalZF.PortableGroundUltrapower
open KYGroundModel.PortableMeasure (NamedChoice CompleteMeasure PressesDown normalize_internal)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1250000
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "z₀" => InternalOmega.zero R M
local notation "ω₀" => InternalOmega.omega R M
local notation "D₁" a => single R M a

theorem measured_has_small_inaccessible (AC : NamedChoice R M) {K U : A}
    (hK : CodedInitial R M K) (hω : R ω₀ K) (hU : CompleteMeasure R M K U) :
    ∃ a, R a K ∧ IsInaccessible R ω₀ a := by
  obtain ⟨_,V,_,_,hV,hN⟩ := normalize_internal R M AC hω hK.1 hU
  let C := actual_ground_candidate_certificate R M AC hV hω
  obtain ⟨i,seed⟩ := exists_actual_chart_identity_seed R M hV C hK hω hN
  let k := literalK R M seed
  let S := FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K V) R
  let j := PortableCandidate.diagonalMap R M C
  have hm : S k (j K) := actual_diagonal_moves_index R M hV C hK hω hN
  have fix := actual_diagonal_literal_below R M hV C hK.1
  have hOld := realizes_measured_inaccessible R M hV hK AC hω
  have hNew : IsInaccessible S (j ω₀) k := chart_literal_inaccessible R M C AC seed fix hOld
  have hBelow (x : A) (hx : R x K) : S (j x) k := by
    change R (j x).val K
    rwa [fix x hx]
  have el : Elementary R S j := PortableCandidate.diagonal_elementary_native R M C
  obtain ⟨a,ha,_,haa⟩ := source_inaccessibles_cofinal_of_target R S j el hm hNew hBelow ω₀ hω
  exact ⟨a,ha,haa⟩

theorem exists_single_stage_system {a : A} (ha : IsInaccessible R ω₀ a) :
    Nonempty (ExactSystem R M (D₁ a) z₀) := by
  apply exists_exact_system R M (D₁ a) z₀
  · intro δ hδ
    exact (InternalOmega.not_mem_zero R M δ hδ).elim
  · intro δ hδ
    exact (InternalOmega.not_mem_zero R M δ hδ).elim
  · intro b hb
    have e := (mem_single R M a b).1 hb
    exact e.symm ▸ inaccessible_initial R M ha

theorem ExactSystem.single_stage_ground_small
    {K a : A} (Y : ExactSystem R M (D₁ a) z₀)
    (hK : CodedInitial R M K) (hω : R ω₀ K)
    (hSL : CodedStrongLimit R M K) (haK : R a K) :
    ∃ μ JP JI, R μ K ∧ CodedInjection R M Y.action.Q μ JP ∧ CodedInjection R M Y.I μ JI := by
  have lp : SidePool R M true K Y.action.Q Y.action.Q := by
    intro p
    refine ⟨fun hp => ⟨hp,?_⟩,And.left⟩
    intro x hx
    obtain ⟨b,i,j,c,e,hba,_,_,_⟩ := (Y.action.conditions p).1 hp |>.1 x hx
    have h := (mem_single R M a b).1 hba
    subst b
    exact ⟨a,_,e,haK⟩
  obtain ⟨μ,J,hm,hJ⟩ := original_add_low_small R M Y.action.conditions lp
    hK hω hSL haK (fun b hb _ => .inl ((mem_single R M a b).1 hb))
  let b := InternalOmega.succ R M a
  have hb : R b K := PortableCohen.internal_initial_succ_closed R M hK hω haK
  have keys : sub R Y.keys (product R M b b) := by
    intro p hp
    obtain ⟨v,i,hv,hi,rfl⟩ := (Y.keyRead p).1 hp
    have e := (mem_single R M a v).1 hv
    subst v
    exact (pair_mem_product R M b b _ _).2 ⟨(InternalOmega.mem_succ R M a a).2 (.inl rfl),
      (InternalOmega.mem_succ R M a i).2 (.inr hi)⟩
  have support : sub R Y.I (power R M (product R M b b)) :=
    fun s hs => (mem_power R M _ _).2 (fun x hx => keys x (((Y.supportRead s).1 hs).1 x hx))
  obtain ⟨γ,pi,hγ,hPi⟩ := product_below_strong_limit R M hK.1 hb hb hSL
  obtain ⟨I,hI⟩ := coded_inclusion R M support
  obtain ⟨J',hJ'⟩ := power_injection_of_coded R M hPi
  obtain ⟨ν,I',hν,hI'⟩ := hSL γ hγ
  obtain ⟨J'',hJ''⟩ := coded_compose R M hI hJ'
  obtain ⟨S,hS⟩ := coded_compose R M hJ'' hI'
  rcases CodedOrdinal.sub_or_sub R M (CodedOrdinal.member R M hK.1 hm)
    (CodedOrdinal.member R M hK.1 hν) with h|h
  · exact ⟨ν,J,S,hν,hJ.sub_codomain R M h,hS⟩
  · exact ⟨μ,J,S,hm,hJ,hS.sub_codomain R M h⟩

/-- The ground choice of a normal measure is used only to find a small
stage. The supplied measure U is neither changed nor assumed normal. -/
theorem exists_small_single_stage_system (AC : NamedChoice R M) {K U : A}
    (hK : CodedInitial R M K) (hω : R ω₀ K) (hU : CompleteMeasure R M K U) :
    ∃ a, R a K ∧ IsInaccessible R ω₀ a ∧
      ∃ Y : ExactSystem R M (D₁ a) z₀,
        ∃ μ JP JI, R μ K ∧ CodedInjection R M Y.action.Q μ JP ∧ CodedInjection R M Y.I μ JI := by
  obtain ⟨a,haK,ha⟩ := measured_has_small_inaccessible R M AC hK hω hU
  obtain ⟨Y⟩ := exists_single_stage_system R M ha
  have hI := realizes_measured_inaccessible R M hU hK AC hω
  exact ⟨a,haK,ha,Y,Y.single_stage_ground_small R M hK hω (inaccessible_initial R M hI).2.2 haK⟩

#print axioms measured_has_small_inaccessible
#print axioms ExactSystem.single_stage_ground_small
#print axioms exists_small_single_stage_system
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
