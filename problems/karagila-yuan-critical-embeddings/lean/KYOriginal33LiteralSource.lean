import KYOriginal33LiteralRank
import KYSyntacticLiteralEastonNegative

/-! Read the rank nonclosure theorem directly on the already constructed
literal uniform-support source model. All local selector/action inputs
come from that source. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
local notation "Ω" => InternalOmega.omega R M
local notation "zero" => InternalOmega.zero R M
variable {D C Cuts κ : A} (X : ActualSource R M D C Cuts κ)
local notation "d" => nativeValues R M X.Q X.G Ω X.Inc X.Act
local notation "P" => Cond R nativeLanguage d
local notation "B" => codeFrame R nativeLanguage d (native_code_laws R M X.Q X.G Ω X.Inc X.Act)
local instance : Preorder P := codePreorder R nativeLanguage d (native_code_laws R M X.Q X.G Ω X.Inc X.Act)
local notation "ck" => ActualSource.checkName R M X

theorem ActualSource.denies_countably_closed_rank_targets
    (hCut : ∀ a L, Edge R C a L → R L κ)
    (F : Set P) (f : GenericOver (obligations B) F)
    (meet : ∀ y : A, (∀ p : P, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (W : WModelOfZF (genericMem B F f))
    {D₀ N G : GenericModel B F f}
    (hD : HierarchyStage (genericMem B F f) W
      (InternalOmega.succ (genericMem B F f) W (classOf B F f (ck κ))) D₀)
    (hN : Transitive (genericMem B F f) (fun x => genericMem B F f x N))
    (e : {x : GenericModel B F f // genericMem B F f x D₀} →
      {x : GenericModel B F f // genericMem B F f x N})
    (hElem : Preserves (On (genericMem B F f)) (On (genericMem B F f)) e)
    (hGraph : ∀ x y, Edge (genericMem B F f) G x.val y ↔ y=(e x).val)
    (hFix : ∀ x : {x : GenericModel B F f // genericMem B F f x D₀},
      genericMem B F f x.val (classOf B F f (ck κ)) → (e x).val=x.val)
    (hMove : ∃ hk : genericMem B F f (classOf B F f (ck κ)) D₀,
      genericMem B F f (classOf B F f (ck κ)) (e ⟨_,hk⟩).val ∧
        NativeOrdinal (genericMem B F f) (e ⟨_,hk⟩).val) :
    ¬ ClosedAt (genericMem B F f) (fun x => genericMem B F f x N)
      (InternalOmega.omega (genericMem B F f) W) := by
  exact PortableCohen.native_no_countableClosure_literalRank R M X.Q C D zero X.G Ω X.Inc X.Act
    (InternalOmega.succ R M zero) zero Ω zero κ (ActualSource.familyActions R M X) rfl
    (fun n => ⟨InternalOmega.succ R M n.val,(ActualSource.selectorActions R M X) n.val n.property⟩)
    (ActualSource.orbitAction R M X) (ActualSource.literalGroup R M X)
    (ActualSource.localSwapPool R M X) (ActualSource.differentBlockPool R M X)
    zero (ActualSource.identity_mem R M X) (ActualSource.identity_acts R M X)
    (fun n g hg => (ActualSource.tail_columns R M X) n.val n.property g hg)
    F f meet W X.geometry.omegaKappa X.geometry.below X.geometry.cofinal X.geometry.kappaInitial.1
    (fun a L he => by
      obtain ⟨_,_,_,_,h⟩ := X.geometry.stage a L he
      exact ⟨h.2.2.1,ActualSource.omega_cutoff R M X he,hCut a L he⟩)
    hD hN e hElem hGraph hFix hMove

#print axioms ActualSource.denies_countably_closed_rank_targets
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
