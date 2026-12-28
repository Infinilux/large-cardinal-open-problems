import KYCor26ChoiceComplete
import KYCor26NativeMeasure
import KYCor26SmallStage
import KYCor26InfiniteDF
import KYCor26MeasuredInitial
import KYCor26DedekindCountableChoice
import KYOriginalSection3Statements

/-! Karagila–Yuan Corollary 2.6. The exact countermodel uses one
Add(α,α) coordinate below the given measurable and finite row supports.
This is a small-system variant of the paper's first Cohen model. -/
namespace KYGroundModel.Q42Composition
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF InternalSeed InternalAtomic
open PortableEaston PortableEaston.Original PortableCheck PortableMeasure
open ZFSyntax Q42Theory Q42Deduction OriginalSection3
open PriorEastonStages (cardAt)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2650000
noncomputable section

theorem corollary_2_6_countermodel {A : Type} [Countable A]
    (R : A → A → Prop) (M : WModelOfZF R) {K U : A}
    (AC : NamedChoice R M) (hK : CodedInitial R M K)
    (hω : R (InternalOmega.omega R M) K) (hU : CompleteMeasure R M K U) :
    ∃ (B : Type) (V : B → B → Prop) (W : WModelOfZF V) (e : EndExtension R V) (U' : B),
      CodedInitial V W (e.map K) ∧ V (InternalOmega.omega V W) (e.map K) ∧
      CompleteMeasure V W (e.map K) U' ∧
      (∀ a, V a U' ↔ sub V a (e.map K) ∧ ∃ b, R b U ∧ sub V (e.map b) a) ∧
      (∀ b, V (e.map b) U' ↔ R b U) ∧
      realize V (UltrapowerChoiceSentence.choiceAt 0 1) ![e.map K,U'] ∧
      ¬ realize V InternalZF.countableChoiceSentence Fin.elim0 := by
  obtain ⟨a,haK,_,Y,μ,JP,JI,hμ,hP,hI⟩ := exists_small_single_stage_system R M AC hK hω hU
  let z := InternalOmega.zero R M
  let Q := Y.action.Q
  let G := Y.action.G
  let act := Y.action.Act
  let orbit := Y.orbit R M
  let j₀ := Y.emptySupport R M
  let d := nativeValues R M Q G Y.I Y.Inc act
  let laws := native_code_laws R M Q G Y.I Y.Inc act
  let B₀ := codeFrame R nativeLanguage d laws
  let P₀ := Cond R nativeLanguage d
  let _inst : Preorder P₀ := codePreorder R nativeLanguage d laws
  let ck := literalCheck R M Q G Y.I Y.Inc act z orbit.topCondition z j₀ orbit.topFixed
  have actions := Y.action.native_actions R M Y.I Y.Inc (Y.directed R M) Y.laws.conjugates
  have id := Y.action.identity_action R M Y.cutPos Y.active
  have through (q : P₀) : ∃ F : Set P₀, q∈F ∧ ∃ f : GenericOver (obligations B₀) F,
      GroundDenseMeeting R M Q G Y.I Y.Inc act F ∧ WModelOfZF (genericMem B₀ F f) := by
    obtain ⟨F,hq,f,meet⟩ := exists_native_generic_meeting R M Q G Y.I Y.Inc act q
    exact ⟨F,hq,f,meet,PortableMove.native_generic_model_ZF_of_source R M Q G Y.I Y.Inc act
      z actions orbit id q F f hq⟩
  obtain ⟨F,f,W,_,meet⟩ := Y.exists_ZF_source R M
  let V := genericMem B₀ F f
  let e := literalCheck_endExtension R M Q G Y.I Y.Inc act z orbit.topCondition orbit.topLargest
    z j₀ orbit.topFixed F f meet
  have strong : CodedStrongLimit R M K :=
    (inaccessible_initial R M (realizes_measured_inaccessible R M hU hK AC hω)).2.2
  obtain ⟨U',meas,read,old⟩ := small_native_generated_measure R M Q G Y.I Y.Inc act z
    orbit.topCondition z j₀ orbit.topFixed orbit.topLargest hU hK.1 strong hμ hP AC F f meet W
  obtain ⟨δ,J,hδ,hJ⟩ := product_below_strong_limit R M hK.1 hμ hμ strong
  obtain ⟨P,hPI⟩ := coded_product R M hP hI
  obtain ⟨L,hL⟩ := coded_compose R M hPI hJ
  have choice := small_native_measure_choice R M Q G Y.I Y.Inc act z orbit.topCondition z j₀
    orbit.topFixed AC hU hδ hL orbit.topLargest Y.commonSupport through F f meet W U'
      (fun b hb => (old b).2 hb)
  have below : sub R (single R M a) K := fun b hb =>
    ((mem_single R M a b).1 hb).symm ▸ haK
  obtain ⟨X,_,_,_,_,_,inf,df⟩ := Y.actual_infinite_dedekind_finite_row R M hK.1 hω below
    ((mem_single R M a a).2 rfl) F f W meet
  exact ⟨_,V,W,e,U',complete_nonprincipal_ordinal_initial V W (e.codedOrdinal_map R V hK.1) meas,
    (e.omega_map R V M W) ▸ (e.mem_iff _ _).2 hω,meas,read,old,choice,
    InternalZF.infinite_dedekind_finite_refutes_AComega V W (B:=X) inf df⟩

def corollary26OmegaBelowAt {n : Nat} (k : Fin n) : Formula n :=
  .ex ((CriticalSentenceParts.omegaAt 0).and (.mem 0 k.succ))

def phi26 : Formula 0 :=
  .ex (.ex ((cardAt 1).and ((corollary26OmegaBelowAt 1).and
    ((GlobalUltrapowerSentence.measureAt 1 0).and
    ((UltrapowerChoiceSentence.choiceAt 1 0).and
      (.not (InternalZF.countableChoiceSentence.rename Fin.elim0)))))))

theorem corollary_2_6_relative_consistency (h : SyntacticallyConsistent sourceTheory) :
    SyntacticallyConsistent (originalTheory phi26) := by
  apply relative_consistency_of_original_construction phi26 _ h
  intro A hA R M K U H
  obtain ⟨B,V,W,e,D,hK,hω,measure,_,_,choice,notAC⟩ :=
    corollary_2_6_countermodel R M H.choice H.initial H.omega_mem H.complete
  let k := e.map K
  let ω := InternalOmega.omega V W
  let ρ : Fin 2 → B := extend D (extend k Fin.elim0)
  let : Nonempty B := ⟨k⟩
  have kCard := (realize_cardAt_internal V W 1 ρ).2 hK
  have o : realize V (corollary26OmegaBelowAt 1) ρ :=
    ⟨ω,(realize_omega_model V W 0 (extend ω ρ)).2 rfl,hω⟩
  have m := (realize_measure V W 1 0 ρ).2 measure
  have c := (PortableGroundUltrapower.realize_choiceAt_any V W 1 0 ρ).2
    ((PortableGroundUltrapower.realize_choiceAt_any V W 0 1 ![k,D]).1 choice)
  have n : ¬ realize V (InternalZF.countableChoiceSentence.rename Fin.elim0) ρ := by
    intro hn
    apply notAC
    have hr := (KaragilaYuan.InternalLos.realize_rename V InternalZF.countableChoiceSentence
      (Fin.elim0 : Fin 0 → Fin 2) ρ).1 hn
    have eq : (fun i : Fin 0 => ρ (Fin.elim0 i)) = (Fin.elim0 : Fin 0 → B) := by
      funext i
      exact i.elim0
    exact eq ▸ hr
  exact original_satisfiable_of_relation V phi26 W ⟨k,D,kCard,o,m,c,n⟩

#print axioms corollary_2_6_countermodel
#print axioms corollary_2_6_relative_consistency
end
end KYGroundModel.Q42Composition
