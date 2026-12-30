import KYRemark32NativeSystem
import KYRemark32SwapNegative

/-! The negative endpoint using the actual completed short support
system, with no separate support assumptions. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF
open KYGroundModel ZFSyntax
open PortableCheck
open KYGroundModel.PortableMeasure (CompleteMeasure)
open KYForcingNames.Atomic (GenericOver)
set_option Elab.async false
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts : A} (X : OriginalAction R M D Cuts)
variable {B I Inc lam : A}
local notation "z" => InternalOmega.zero R M
local notation "Ω" => InternalOmega.omega R M
local notation "d" => nativeValues R M X.Q X.G I Inc X.Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)

theorem ShortSystem.no_measure_choice {K : A}
    (system : ShortSystem R M X B I Inc lam)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (active : ∀ a, R a D → R Ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a)
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) (cutPos : ∀ δ, R δ Cuts → R z δ)
    (reg : LiteralRegular R M K) (hLam : sub R lam K) (hω : R Ω K) (subD : sub R D K)
    (strictCofinal : ∀ i, R i K → ∃ a, R a D ∧ R i a)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) :
    let V := genericMem B₀ F hF
    let κ := classOf B₀ F hF (literalCheck R M X.Q X.G I Inc X.Act
      z system.orbit.topCondition z system.seed system.orbit.topFixed K)
    ∀ U, CompleteMeasure V W κ U →
      ¬ realize V (UltrapowerChoiceSentence.choiceAt (0 : Fin 2) 1) ![κ,U] :=
  X.no_measure_choiceAt_of_short_supports R M system.orbit system.seed system.atoms F hF W
    system.keys (fun m hm => (system.short m).1 hm) system.incidence system.meet
    active cut cutPos reg hLam hω subD strictCofinal meet

#print axioms ShortSystem.no_measure_choice
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
