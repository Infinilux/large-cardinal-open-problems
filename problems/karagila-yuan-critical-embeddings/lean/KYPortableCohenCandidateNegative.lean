import KYPortableCohenOrbitNegative
import KYPortableCandidateLos

/-! Q4.2's negative clause for the same native Cohen W. The diagonal,
its transitive target, all finite transfers and the pure diagonal
agreement are outputs of the literal candidate, not separate inputs. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GlobalUltrapowerSentence
open PortableCheck PortableMove PortableCandidate
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q C D top G I Inc Act one zero Ω i₀ κ : A)
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
variable (Csys : FamilyActions R M Q C D top G I Inc Act one Ω i₀)
local notation "ck" => literalCheck R M Q G I Inc Act top Csys.topCondition i₀ Csys.seedIn Csys.topFixed

theorem native_no_successorClosed_literalCohen_of_candidate
    (hΩ : Ω=InternalOmega.omega R M) (Ssys : ∀ n : {n : A // R n Ω}, SData R M Q C D top G I Inc Act one zero n.val)
    (system : OrbitAction R M Q G I Inc Act top)
    (H : LiteralGroupLaws R M Q G I Inc Act)
    (pool : ∀ a L (hL : Edge R C a L), SwapPool R M Q C D top G I Inc Act one zero Ω i₀ Csys a L hL)
    (dPool : ∀ a L, Edge R C a L → DifferentBlockPool R M Q one zero Ω a L)
    (id : A) (hid : R id G) (fixId : ∀ p, R p Q → CondMove R M Act id p p)
    (bounded : ∀ (n : {n : A // R n Ω}) g (hg : R g G), ∃ γ, R γ κ ∧
      ∀ a L (hL : Edge R C a L), R γ a ∨ γ=a →
        ((Ssys n).2.rows a L hL).column id hid ⟨zero,(Ssys n).2.zeroIn a L hL⟩ =
        ((Ssys n).2.rows a L hL).column g hg ⟨zero,(Ssys n).2.zeroIn a L hL⟩)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF))
    (hκ : NativeOrdinal (genericMem B₀ F hF) (classOf B₀ F hF (ck κ)))
    (hωκ : R Ω κ)
    (hSub : FiniteRowTransfer.Subset R D κ) (hCo : Cofinal R D κ)
    (K U : GenericModel B₀ F hF)
    (candidate : realize (genericMem B₀ F hF) (globalCriticalUltrapowerAt 0 1 2)
      (![classOf B₀ F hF (ck κ),K,U,InternalOmega.omega (genericMem B₀ F hF) W] :
        Fin 4 → GenericModel B₀ F hF)) :
    ¬ realize (genericMem B₀ F hF) (successorClosedAt 0 1 2 3)
      (![classOf B₀ F hF (ck κ),K,U,InternalOmega.omega (genericMem B₀ F hF) W] :
        Fin 4 → GenericModel B₀ F hF) := by
  let Wmem := genericMem B₀ F hF
  let ρ : Fin 4 → GenericModel B₀ F hF :=
    ![classOf B₀ F hF (ck κ),K,U,InternalOmega.omega Wmem W]
  have C' : Certificate Wmem W K U := candidate_of_realization Wmem W 0 1 2 ρ candidate
  let e := diagonalMap Wmem W C'
  have hD : DiagonalAgreement Wmem e K U :=
    fun k u a y σ hk hu => diagonalMap_agreement Wmem W C' k u a y σ hk hu
  exact native_no_successorClosed_literalCohen R M Q C D top G I Inc Act one zero Ω i₀ κ Csys
    hΩ Ssys system H pool dPool id hid fixId bounded F hF meet W hκ hωκ hSub hCo K U e
    (range_transitive Wmem W K U) (diagonal_preserves_native Wmem W C') hD candidate.2.2.2.2

#print axioms native_no_successorClosed_literalCohen_of_candidate
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen
