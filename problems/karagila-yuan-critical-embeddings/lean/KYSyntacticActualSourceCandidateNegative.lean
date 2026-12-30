import KYSyntacticLiteralEastonNegative
import KYPortableCandidateLos

/-! The original quantified Q4.2 negative clause in the literal symmetric
source, from the candidate's own coded quotient/collapse charts. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GlobalUltrapowerSentence
open PortableMove PortableCheck PortableCandidate
open KYForcingNames.Atomic (GenericOver)

set_option Elab.async false
set_option maxHeartbeats 1500000

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D C Cuts κ : A} (S : ActualSource R M D C Cuts κ)
local notation "Ω₀" => InternalOmega.omega R M
local notation "zz₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M S.Q S.G Ω₀ S.Inc S.Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M S.Q S.G Ω₀ S.Inc S.Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M S.Q S.G Ω₀ S.Inc S.Act)
local notation "ck" => ActualSource.checkName R M S

theorem ActualSource.no_successorClosed_of_candidate
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF)) (K U : GenericModel B₀ F hF)
    (candidate : realize (genericMem B₀ F hF) (globalCriticalUltrapowerAt 0 1 2)
      (![classOf B₀ F hF (ck κ),K,U,InternalOmega.omega (genericMem B₀ F hF) W] :
        Fin 4 → GenericModel B₀ F hF)) :
    ¬ realize (genericMem B₀ F hF) (successorClosedAt 0 1 2 3)
      (![classOf B₀ F hF (ck κ),K,U,InternalOmega.omega (genericMem B₀ F hF) W] :
        Fin 4 → GenericModel B₀ F hF) := by
  let V := genericMem B₀ F hF
  let ρ : Fin 4 → GenericModel B₀ F hF := ![classOf B₀ F hF (ck κ),K,U,InternalOmega.omega V W]
  have hC : Certificate V W K U := candidate_of_realization V W 0 1 2 ρ candidate
  let e := diagonalMap V W hC
  have hD : DiagonalAgreement V e K U :=
    fun kv uv x y σ hk hu => diagonalMap_agreement V W hC kv uv x y σ hk hu
  exact ActualSource.no_successorClosed R M S F hF meet W K U e
    (range_transitive V W K U) (diagonal_preserves_native V W hC) hD candidate.2.2.2.2

theorem ActualSource.denies_closed_candidates
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF)) :
    realize (genericMem B₀ F hF) (noClosedAt 0 1)
      (![classOf B₀ F hF (ck κ),InternalOmega.omega (genericMem B₀ F hF) W] :
        Fin 2 → GenericModel B₀ F hF) := by
  let V := genericMem B₀ F hF
  let X := GenericModel B₀ F hF
  let k := classOf B₀ F hF (ck κ)
  let ω := InternalOmega.omega V W
  rintro ⟨K,U,hC,hClose⟩
  let σ : Fin 4 → X := extend U (extend K (![k,ω] : Fin 2 → X))
  let π : Fin 4 → Fin 4 := ![2,1,0,3]
  have e : (σ ∘ π) = (![k,K,U,ω] : Fin 4 → X) := by
    funext i
    fin_cases i <;> rfl
  have hC' : realize V (globalCriticalUltrapowerAt 0 1 2) (![k,K,U,ω] : Fin 4 → X) := by
    rw [← e]
    exact (GroundOrbit.realize_relabel V π _ σ).1 hC
  have hClose' : realize V (successorClosedAt 0 1 2 3) (![k,K,U,ω] : Fin 4 → X) := by
    rw [← e]
    exact (GroundOrbit.realize_relabel V π _ σ).1 hClose
  exact ActualSource.no_successorClosed_of_candidate R M S F hF meet W K U hC' hClose'

#print axioms ActualSource.no_successorClosed_of_candidate
#print axioms ActualSource.denies_closed_candidates
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
