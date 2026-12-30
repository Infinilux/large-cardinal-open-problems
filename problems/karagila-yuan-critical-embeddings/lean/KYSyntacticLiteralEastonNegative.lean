import KYSyntacticLiteralEastonLocalNegative
import KYPortableCohenOrbitNegative

set_option Elab.async false
set_option maxHeartbeats 1300000

/-! The actual source condition pool discharges every local sparse
no-choice and disjointness premise. The resulting original negative
endpoint needs only source geometry and the same W/candidate chart. -/

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GlobalUltrapowerSentence
open PortableMove PortableCheck
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "Ω₀" => InternalOmega.omega R M
local notation "zz₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M zz₀
local notation "Bit₀" => upair R M zz₀ z₁

variable {D C Cuts κ : A} (S : ActualSource R M D C Cuts κ)

local notation "d" => nativeValues R M S.Q S.G Ω₀ S.Inc S.Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M S.Q S.G Ω₀ S.Inc S.Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M S.Q S.G Ω₀ S.Inc S.Act)
def ActualSource.checkName (a : A) : HSCode R nativeLanguage d :=
  literalCheck R M S.Q S.G Ω₀ S.Inc S.Act zz₀ (ActualSource.orbitAction R M S).topCondition zz₀
    (InternalOmega.omega_inductive R M).1 (ActualSource.orbitAction R M S).topFixed a

local notation "ck" => ActualSource.checkName R M S

theorem ActualSource.checkKappa_isOrdinal (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) :
    NativeOrdinal (genericMem B₀ F hF) (classOf B₀ F hF (ck κ)) := by
  have cover := literalCheck_eval_members R M S.Q S.G Ω₀ S.Inc S.Act zz₀
    (ActualSource.orbitAction R M S).topCondition (ActualSource.orbitAction R M S).topLargest zz₀
    (InternalOmega.omega_inductive R M).1 (ActualSource.orbitAction R M S).topFixed F hF meet
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  have trans (a : A) (h : CodedOrdinal R a) : TransSet V (val (ck a)) := by
    intro x y hx hy
    obtain ⟨u,hu,eu⟩ := (cover a x).mp hx
    obtain ⟨v,hv,ev⟩ := (cover u y).mp (eu ▸ hy)
    exact (cover a y).mpr ⟨v,h.1 v u hv hu,ev⟩
  refine ⟨trans κ S.geometry.kappaInitial.1,?_⟩
  intro y hy
  obtain ⟨a,ha,e⟩ := (cover κ y).mp hy
  exact e.symm ▸ trans a (CodedOrdinal.member R M S.geometry.kappaInitial.1 ha)

theorem ActualSource.no_successorClosed (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B₀ F hF))
    (K U : GenericModel B₀ F hF)
    (e : GenericModel B₀ F hF → Subtype (Range (genericMem B₀ F hF) K U))
    (hN : Transitive (genericMem B₀ F hF) (Range (genericMem B₀ F hF) K U))
    (hPres : Preserves (genericMem B₀ F hF) (On (genericMem B₀ F hF)) e)
    (hDiag : DiagonalAgreement (genericMem B₀ F hF) e K U)
    (hCrit : realize (genericMem B₀ F hF) (criticalAt 0 1 2)
      (![classOf B₀ F hF (ck κ),K,U,InternalOmega.omega (genericMem B₀ F hF) W] :
        Fin 4 → GenericModel B₀ F hF)) :
    ¬ realize (genericMem B₀ F hF) (successorClosedAt 0 1 2 3)
      (![classOf B₀ F hF (ck κ),K,U,InternalOmega.omega (genericMem B₀ F hF) W] :
        Fin 4 → GenericModel B₀ F hF) :=
  PortableCohen.native_no_successorClosed_literalCohen R M S.Q C D zz₀ S.G Ω₀ S.Inc S.Act
    z₁ zz₀ Ω₀ zz₀ κ (ActualSource.familyActions R M S) rfl
    (fun n => ⟨InternalOmega.succ R M n.val,(ActualSource.selectorActions R M S) n.val n.property⟩)
    (ActualSource.orbitAction R M S) (ActualSource.literalGroup R M S) (ActualSource.localSwapPool R M S) (ActualSource.differentBlockPool R M S) zz₀ (ActualSource.identity_mem R M S) (ActualSource.identity_acts R M S)
    (fun n g hg => (ActualSource.tail_columns R M S) n.val n.property g hg)
    F hF meet W ((ActualSource.checkKappa_isOrdinal R M S) F hF meet) S.geometry.omegaKappa S.geometry.below S.geometry.cofinal
    K U e hN hPres hDiag hCrit

#print axioms ActualSource.no_successorClosed
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
