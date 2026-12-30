import KYOriginal31PureNegative
import KYOriginal31CriticalInitial
import KYOriginalSection3Statements

/-! The original §3.1 pure answer in the exact same native source model:
connect the actual amenable lift, its rank-critical statement, and the
cofinal-family refutation of all internal measure choices. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax FiniteRowTransfer Q42Theory OriginalSection3
open PortableMove PortableCheck PortableGroundUltrapower
open KYGroundModel.PortableMeasure
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
universe u v
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts : A} (X : OriginalAction R M D Cuts)
variable {I Inc : A}
local notation "z₀" => InternalOmega.zero R M
local notation "Ω₀" => InternalOmega.omega R M
local notation "d" => nativeValues R M X.Q X.G I Inc X.Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)
theorem OriginalAction.realize_phi31_of_exact_original_lift {B K : A}
    (orbit : OrbitAction R M X.Q X.G I Inc X.Act z₀) (seed : R z₀ I)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (keys : RowKeyPool R M D B) (hI : ∀ e, R e I ↔ FiniteSupport R M B e)
    (inc : OriginalIncidence R M I X.G Inc)
    (active : ∀ a, R a D → R Ω₀ a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a)
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) (cutPos : ∀ δ, R δ Cuts → R z₀ δ)
    (hκ : CodedOrdinal R K) (hω : R Ω₀ K) (subD : sub R D K)
    (strictCofinal : ∀ i, R i K → ∃ a, R a D ∧ R i a)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    {T : Type v} (rT : T → T → Prop) (mT : WModelOfZF rT)
    (e : EndExtension rT (genericMem B₀ F hF)) (j : GenericModel B₀ F hF → T) (elem : Elementary (genericMem B₀ F hF) rT j)
    {σ : T} (inside : rT σ (j (classOf B₀ F hF (literalCheck R M X.Q X.G I Inc X.Act z₀ orbit.topCondition z₀ seed orbit.topFixed K))))
    (seedCut : ∀ y, rT y σ ↔ ∃ x, genericMem B₀ F hF x (classOf B₀ F hF (literalCheck R M X.Q X.G I Inc X.Act z₀ orbit.topCondition z₀ seed orbit.topFixed K)) ∧ y=j x)
    (images : ∀ D : GenericModel B₀ F hF, ∃ L, ∀ a b, InternalSeed.Edge (genericMem B₀ F hF) W L a b ↔ genericMem B₀ F hF a D ∧ b=e.map (j a))
    (hPos : realize (genericMem B₀ F hF) (someRankCriticalAt (1 : Fin 2) 0) ![InternalOmega.omega (genericMem B₀ F hF) W,classOf B₀ F hF (literalCheck R M X.Q X.G I Inc X.Act z₀ orbit.topCondition z₀ seed orbit.topFixed K)]) :
    realize (genericMem B₀ F hF) phi31 Axioms.emptyEnv := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  let ck := literalCheck R M X.Q X.G I Inc X.Act z₀ orbit.topCondition z₀ seed orbit.topFixed
  let W₀ := GenericModel B₀ F hF
  let ω := InternalOmega.omega V W
  let κ := val (ck K)
  have cover := literalCheck_eval_members R M X.Q X.G I Inc X.Act z₀ orbit.topCondition orbit.topLargest
    z₀ seed orbit.topFixed F hF meet
  obtain ⟨hκO,hκω⟩ := checked_index_ordinal_omega R M V W (fun a => val (ck a)) cover hκ hω
  have hκI := initial_of_owned_critical_cut V W rT mT e j elem hκO inside seedCut images
  have negative := X.no_measure_choiceAt R M orbit seed F hF W keys hI inc active cut cutPos
    hκ ⟨Ω₀,hω⟩ subD strictCofinal meet hκI hκω
  change ∃ k n : W₀, realize V (CriticalSentenceParts.omegaAt (0 : Fin 2))
        (extend n (extend k Axioms.emptyEnv)) ∧
      (realize V (someRankCriticalAt (1 : Fin 2) 0) (extend n (extend k Axioms.emptyEnv)) ∧
      ¬ ∃ U, realize V (GlobalUltrapowerSentence.measureAt (2 : Fin 3) 0)
        (extend U (extend n (extend k Axioms.emptyEnv))) ∧
        realize V (UltrapowerChoiceSentence.choiceAt (2 : Fin 3) 0)
          (extend U (extend n (extend k Axioms.emptyEnv))))
  refine ⟨κ,ω,(realize_omegaAt_internal V W 0 _).2 rfl,?_⟩
  have env : extend ω (extend κ Axioms.emptyEnv)= (![ω,κ] : Fin 2 → W₀) := by
    funext i
    fin_cases i <;> rfl
  rw [env]
  refine ⟨hPos,?_⟩
  rintro ⟨U,hU,hUChoice⟩
  let ρ : Fin 3 → W₀ := extend U ![ω,κ]
  have m : CompleteMeasure V W κ U := (realize_measure V W 2 0 ρ).1 hU
  have hStd : realize V (UltrapowerChoiceSentence.choiceAt (0 : Fin 2) 1) ![κ,U] :=
    (realize_choiceAt_any V W 0 1 ![κ,U]).2 ((realize_choiceAt_any V W 2 0 ρ).1 hUChoice)
  exact negative U m hStd

#print axioms OriginalAction.realize_phi31_of_exact_original_lift
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original

