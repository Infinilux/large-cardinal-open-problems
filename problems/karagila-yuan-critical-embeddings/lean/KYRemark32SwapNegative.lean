import KYRemark32SwapLaws
import KYOriginal31PureNegative
import KYCor26MeasuredInitial
import KYOriginal31CriticalInitial

/-! Negative half of Remark 3.2 in any actual native source quotient
with the specified short row-key supports. No choice or cardinal
preservation in the quotient is presumed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer
open PortableGroundUltrapower PortableMove PortableCheck PortableCohen.Original31
open KYGroundModel.PortableMeasure (CompleteMeasure complete_nonprincipal_ordinal_initial)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts : A} (X : OriginalAction R M D Cuts)
variable {I Inc : A}
local notation "z₀" => InternalOmega.zero R M
local notation "z₁" => InternalOmega.succ R M z₀
local notation "Ω" => InternalOmega.omega R M
local notation "d" => nativeValues R M X.Q X.G I Inc X.Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M X.Q X.G I Inc X.Act)
theorem OriginalAction.no_measure_choiceAt_of_short_supports {B lam K : A}
    (orbit : OrbitAction R M X.Q X.G I Inc X.Act z₀)
    (seed : R z₀ I)
    (atoms : ∀ a ξ, R a D → R ξ a → R (single R M (pair R M a ξ)) I)
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (keys : RowKeyPool R M D B)
    (supports : ∀ m, R m I → sub R m B ∧ ∃ δ J, R δ lam ∧ CodedInjection R M m δ J)
    (inc : OriginalIncidence R M I X.G Inc)
    (meetSupports : PortableSlice.MeetSupports R M X.G I Inc)
    (active : ∀ a, R a D → R Ω a ∧ CodedInitial R M a ∧ CodedStrongLimit R M a)
    (cut : ∀ δ, R δ Cuts → CodedOrdinal R δ) (cutPos : ∀ δ, R δ Cuts → R z₀ δ)
    (reg : LiteralRegular R M K) (hLam : sub R lam K) (hω : R Ω K) (subD : sub R D K)
    (strictCofinal : ∀ i, R i K → ∃ a, R a D ∧ R i a)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y) :
    let V := genericMem B₀ F hF
    let κ := classOf B₀ F hF (literalCheck R M X.Q X.G I Inc X.Act
      z₀ orbit.topCondition z₀ seed orbit.topFixed K)
    ∀ U, CompleteMeasure V W κ U →
      ¬ realize V (UltrapowerChoiceSentence.choiceAt (0 : Fin 2) 1) ![κ,U] := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  let ck := literalCheck R M X.Q X.G I Inc X.Act z₀ orbit.topCondition z₀ seed orbit.topFixed
  let κ := val (ck K)
  have cover := literalCheck_eval_members R M X.Q X.G I Inc X.Act
    z₀ orbit.topCondition orbit.topLargest z₀ seed orbit.topFixed F hF meet
  obtain ⟨hκO,hωκ⟩ := checked_index_ordinal_omega R M V W (fun a => val (ck a)) cover reg.1.1 hω
  let S := X.stageActionsOfLabels R M seed atoms inc orbit
  have swap := X.bounded_support_swap_laws R M keys seed atoms supports inc orbit active cut
    cutPos reg hLam ⟨Ω,hω⟩ subD
  let H := X.literalLaws R M I Inc orbit.conjugate
  have rowsNonempty (a : A) (ha : R a D) : R z₀ a :=
    (active a ha).2.1.1.1 z₀ Ω (InternalOmega.omega_inductive R M).1 (active a ha).1
  change ∀ U, CompleteMeasure V W κ U →
    ¬ realize V (UltrapowerChoiceSentence.choiceAt (0 : Fin 2) 1) ![κ,U]
  intro U hU hChoice
  have hκI : CodedInitial V W κ := complete_nonprincipal_ordinal_initial V W hκO hU
  have neg := no_elementary_measure_ultrapower_of_original_geometry
    R M X.Q D X.G I Inc X.Act z₀ z₀ z₁ S F hF W swap H meetSupports strictCofinal
    rowsNonempty meet hκI hωκ
  have choice := uChoice_of_relChoiceAny V W hU ((realize_choiceAt_any V W 0 1 _).1 hChoice)
  exact neg U hU ((spector_theorem_2_5 V W κ (measure V W κ hU)).1.2 choice)

#print axioms OriginalAction.no_measure_choiceAt_of_short_supports
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston.Original
