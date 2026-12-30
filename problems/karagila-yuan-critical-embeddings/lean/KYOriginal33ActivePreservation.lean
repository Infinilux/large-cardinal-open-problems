import KYOriginal33NativePalette
import KYOriginal33LeastFloor
import KYOriginalExactSystem
import KYPortableExactStageImage

/-! Every old active inaccessible stage remains an initial ordinal in
the literal Add(α,α) symmetric model.  The source-stage-cardinal premise
of the exact high-stage proof can be discharged in that same quotient. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF KYGroundModel ZFSyntax PortableCheck PortableMove
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
universe u
noncomputable section
variable {A : Type u} [Countable A] (R : A → A → Prop) (M : WModelOfZF R)
variable {κ D CT Cuts : A} (Y : ExactSystem R M D Cuts)
local notation "z₀" => InternalOmega.zero R M
local notation "ω₀" => InternalOmega.omega R M
local notation "d" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "P" => Cond R nativeLanguage d
local notation "BP" => codeFrame R nativeLanguage d
  (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R nativeLanguage d
  (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local notation "orb" => Y.orbit R M
local notation "rs" => Y.emptySupport R M
local notation "ck" => literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
  z₀ (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed

theorem ExactSystem.actual_active_stage_initial
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    (stage : ExactStageTables R M ω₀ κ D CT Cuts)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : GroundDenseMeeting R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act F)
    (N : WModelOfZF (genericMem BP F f)) {α : A} (ha : R α D) :
    CodedInitial (genericMem BP F f) N (classOf BP F f (ck α)) := by
  let S := genericMem BP F f
  let j := classOf BP F f
  let e := literalCheck_endExtension R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    z₀ (Y.orbit R M).topCondition (Y.orbit R M).topLargest z₀ rs (Y.orbit R M).topFixed F f meet
  have hκ := (inaccessible_initial R M stage.inaccessible).2.1.1
  have ac := Y.action.native_actions R M Y.I Y.Inc (Y.directed R M) Y.laws.conjugates
  have ident := Y.action.identity_action R M Y.cutPos Y.active
  have through (q : P) : ∃ F' : Set P, q∈F' ∧ ∃ f' : GenericOver (obligations BP) F',
      WModelOfZF (genericMem BP F' f') ∧ GroundDenseMeeting R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act F' := by
    obtain ⟨F',hq,f',hMeet⟩ :=
      exists_native_generic_meeting R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act q
    exact ⟨F',hq,f',native_generic_model_ZF_of_source R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act z₀
      ac orb ident q F' f' hq,hMeet⟩
  have hα := (Y.active α ha).2.1
  have cuts (δ : A) (hδ : R δ Cuts) : R z₀ δ ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => δ) :=
    ⟨Y.cutPos δ hδ,(realize_literalRegular R M 0 (fun _ : Fin 1 => δ)).2
      ((stage.cutoffs δ).1 hδ).2.2⟩
  have active (a : A) (hA : R a D) : R ω₀ a ∧
      realize R (PriorEastonStages.regularAt 0) (fun _ : Fin 1 => a) ∧ CodedStrongLimit R M a :=
    ⟨(Y.active a hA).1,(realize_literalRegular R M 0 (fun _ : Fin 1 => a)).2
      ((realize_literalRegular R M 0 (![a,ω₀] : Fin 2 → A)).1 ((stage.stages a).1 hA).2.1.2.1),
      (Y.active a hA).2.2⟩
  refine ⟨e.codedOrdinal_map R S hα.1,?_⟩
  rintro b hb ⟨g,hg⟩
  obtain ⟨β,hβα,eq⟩ := e.lift_member α b hb
  obtain ⟨floor,H,T,base,I,hfloor,hβ,hfα,hBase,hJ,hClosed,_,_,factor,lit,ord⟩ :=
    original_add_least_floor_factor R M AC hκ (fun a ha => ((stage.stages a).1 ha).1)
      ha hβα Y.action.conditions Y.action.width Y.action.widths cuts active
  have hI := (Y.active floor hfloor).2.1.1
  obtain ⟨K,hK⟩ := coded_inclusion R M (show sub R β β from fun _ h => h)
  obtain ⟨J',hJ'⟩ := coded_product R M hJ hK
  obtain ⟨γ,Pg,hγ,hPg⟩ := product_below_strong_limit R M hI hBase hβ (Y.active floor hfloor).2.2
  obtain ⟨L,hL⟩ := coded_compose R M hJ' hPg
  change j (ck β)=b at eq
  have hCode : CodedBijection S N (j (ck β)) (j (ck α)) g := eq.symm ▸ hg
  obtain ⟨a,he⟩ := Quotient.exists_rep g
  change j a=g at he
  have hFn : InternalSeed.FunctionCode S N (j a) (j (ck β)) (j (ck α)) :=
    ⟨fun i hi => he.symm ▸ hCode.total i hi,fun p hp => hCode.entries p (he ▸ hp),
      fun i y y' h h' => hCode.single i y y' (he ▸ h) (he ▸ h')⟩
  have hOnto (y : _) (hy : S y (j (ck α))) :
      ∃ x, S x (j (ck β)) ∧ InternalSeed.Edge S N (j a) x y :=
    he.symm ▸ hCode.onto y hy
  exact native_no_check_surjection_from_short_factor R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    z₀ (Y.orbit R M).topCondition z₀ rs (Y.orbit R M).topFixed (Y.orbit R M).topLargest AC through hI hγ hfα hα
    ⟨ω₀,(Y.active α ha).1⟩ hClosed hL factor lit ord F f N a hFn hOnto

theorem ExactSystem.all_actual_active_stages_initial
    (AC : KYGroundModel.PortableMeasure.NamedChoice R M)
    (stage : ExactStageTables R M ω₀ κ D CT Cuts)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : GroundDenseMeeting R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act F)
    (N : WModelOfZF (genericMem BP F f)) :
    ∀ α, genericMem BP F f α (classOf BP F f (ck D)) →
      CodedInitial (genericMem BP F f) N α := by
  intro α hα
  obtain ⟨a,ha,eq⟩ := (literalCheck_eval_members R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    z₀ (Y.orbit R M).topCondition (Y.orbit R M).topLargest z₀ rs (Y.orbit R M).topFixed F f meet D α).1 hα
  exact eq.symm ▸ Y.actual_active_stage_initial R M AC stage F f meet N ha

#print axioms ExactSystem.actual_active_stage_initial
#print axioms ExactSystem.all_actual_active_stages_initial
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
