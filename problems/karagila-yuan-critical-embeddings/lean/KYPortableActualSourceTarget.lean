import KYPortableActualSourceModel
import KYSyntacticActualSourceCandidateNegative
import KYSyntacticPreparedEndpoint
import KYQ42Composition

/-! Combine the original positive and negative sentences on the
literal same source model and checked critical ordinal. The negative
side follows from the actual source Easton construction. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF KYGroundModel ZFSyntax GroundOrbit
open KYGroundModel.GlobalUltrapowerSentence
open KYGroundModel.Q42Theory
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D C Cuts K : A} (X : ActualSource R M D C Cuts K)
local notation "ω₀" => InternalOmega.omega R M
local notation "d" => nativeValues R M X.Q X.G ω₀ X.Inc X.Act
local notation "Laws" => native_code_laws R M X.Q X.G ω₀ X.Inc X.Act
local notation "P" => Cond R nativeLanguage d
local notation "B" => codeFrame R nativeLanguage d Laws
local instance : Preorder P := codePreorder R nativeLanguage d Laws

theorem ActualSource.realizes_original_Q42
    (F : Set P) (f : GenericOver (obligations B) F)
    (meet : ∀ E : A, (∀ p : P, ∃ q≤p, R q.val E) → ∃ q∈F, R q.val E)
    (W : WModelOfZF (genericMem B F f))
    (positive : let κ := classOf B F f (X.checkName R M K)
      let ω := InternalOmega.omega (genericMem B F f) W
      realize (genericMem B F f) (uncountableCardinalAt 1 0) ![ω,κ] ∧
        realize (genericMem B F f) (positiveWitnessAt false 1) ![ω,κ]) :
    realize (genericMem B F f) (PhiKY false) Axioms.emptyEnv := by
  let V := genericMem B F f
  let κ := classOf B F f (X.checkName R M K)
  let ω := InternalOmega.omega V W
  have hn := ActualSource.denies_closed_candidates R M X F f meet W
  let swap : Fin 2 → Fin 2 := ![1,0]
  have form : relabel swap (noClosedAt 0 1) = noClosedAt 1 0 := rfl
  have env : (![ω,κ] : Fin 2 → GenericModel B F f) ∘ swap = ![κ,ω] := by
    funext i
    fin_cases i <;> rfl
  have hN : realize V (noClosedAt 1 0) ![ω,κ] := by
    rw [← form,realize_relabel,env]
    exact hn
  exact ⟨κ,ω,(realize_omegaAt_internal V W 0 ![ω,κ]).2 rfl,positive.1,positive.2,hN⟩

#print axioms ActualSource.realizes_original_Q42
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
