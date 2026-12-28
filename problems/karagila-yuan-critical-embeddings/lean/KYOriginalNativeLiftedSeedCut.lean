import KYPortableLiftedSeedCut
import KYPortableSourceCheckedKappa

/-! Apply the literal checked-seed argument to the genuine Easton
source and its actual same-head lifted quotient. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail.OriginalPair
open InternalLos InternalZF InternalSeed PortableMove
open KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown)
open PortableEaston PortableGroundUltrapower
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section

universe u v w
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {K U seedGraph : A} (Q G I Inc Act : A)
variable (C : PortableCandidate.Certificate R M K U)
local notation "zero" => InternalOmega.zero R M
local notation "vP" => nativeValues R M Q G I Inc Act
local notation "P" => Cond R nativeLanguage vP
local notation "BP" => codeFrame R nativeLanguage vP (native_code_laws R M Q G I Inc Act)
local instance : Preorder P := codePreorder R nativeLanguage vP (native_code_laws R M Q G I Inc Act)
local notation "QT" => ChartTarget (K:=K) (U:=U) R
local notation "QTmem" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
local notation "j₀" => PortableCandidate.diagonalMap R M C

/- The target root reader and literal name transport suffice, without
any independent assertion that the lifted seed is the critical cut. -/
theorem checked_seed_of_native_lift {T : Type v} {Y : Type w} [Preorder T]
    (orbit : OrbitAction R M Q G I Inc Act zero) (seed : R zero I)
    (hU : CompleteMeasure R M K U) (hN : PressesDown R M K U)
    (hκ : CodedInitial R M K) (hω : R (InternalOmega.omega R M) K)
    (seed₀ : ChartIdentitySeed R M (K:=K) (U:=U) seedGraph)
    (BQ : Frame (P × T) Y) (F : Set P) (H : Set T)
    (f : GenericOver (obligations BP) F) (g : GenericOver (obligations BQ) (F ×ˢ H))
    (lift : SameHeadLift BP BQ F H) (meet : PortableBucket.MeetsGround R M Q G I Inc Act F)
    (p : P × T → QT) (nq : Y → QT)
    (reads : RootReader QTmem (chartTarget_ZF R M C) BQ (F ×ˢ H) g p nq)
    (top : P × T) (topIn : top ∈ F ×ˢ H) (topEq : p top=j₀ zero)
    (qInject : Function.Injective nq)
    (cq : QT → Y) (checks : ∀ y, PortableCheck.Check QTmem (p top) y (nq (cq y)))
    (names : ∀ a, nq (lift.names a)=j₀ a.val) :
    let l := actualLiftQuotient BP BQ F H f g lift
    let k := classOf BP F f (PortableCheck.literalCheck R M Q G I Inc Act zero orbit.topCondition zero seed orbit.topFixed K)
    let σ := classOf BQ (F ×ˢ H) g (cq (literalK R M seed₀))
    genericMem BQ (F ×ˢ H) g σ (l k) ∧
      ∀ y, genericMem BQ (F ×ˢ H) g y σ ↔ ∃ b, genericMem BP F f b k ∧ y=l b := by
  let cp := PortableCheck.literalCheck R M Q G I Inc Act zero orbit.topCondition zero seed orbit.topFixed
  let clP := classOf BP F f
  let clQ := classOf BQ (F ×ˢ H) g
  let l := actualLiftQuotient BP BQ F H f g lift
  let N := chartTarget_ZF R M C
  have comm (a : A) : l (clP (cp a)) = clQ (cq (j₀ a)) := by
    have eq := lift_checked_name R QTmem N j₀ (PortableCandidate.diagonal_elementary_native R M C)
      zero Subtype.val nq qInject cp cq lift.names (PortableCheck.literalCheck_exact R M Q G I Inc Act zero orbit.topCondition zero seed orbit.topFixed)
      (fun x => topEq ▸ checks x) names a
    exact congrArg clQ eq
  exact literal_lifted_seed_cut R M C hU hκ hω hN seed₀
    (genericMem BP F f) (genericMem BQ (F ×ˢ H) g) (clP ∘ cp) (clQ ∘ cq) l
    (PortableCheck.literalCheck_eval_members R M Q G I Inc Act zero orbit.topCondition orbit.topLargest zero seed orbit.topFixed F f meet)
    (checked_members_of_rootReader QTmem N BQ (F ×ˢ H) g p nq reads top topIn qInject cq checks) comm

#print axioms checked_seed_of_native_lift
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail.OriginalPair


