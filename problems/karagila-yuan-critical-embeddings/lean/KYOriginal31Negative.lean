import KYOriginal31NativeFamily

/-! Same-model negative endpoint of §3.1: derive failure of Spector's
U-choice simultaneously for every model-owned measure on the checked κ. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen.Original31

open InternalLos InternalZF
open KYGroundModel ZFSyntax FiniteRowTransfer GroundHS GroundDischarge
open PortableCheck PortableMove PortableGroundUltrapower
open KYGroundModel.PortableMeasure (CompleteMeasure)
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable (Q D G I Inc Act top i₀ one : A)
local notation "zero" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "B₀" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)

variable (S : StageActions R M Q D G I Inc Act top i₀ one)
local notation "ck" => literalCheck R M Q G I Inc Act top S.topCondition i₀ S.seedIn S.topFixed
local notation "row" => singleRow R M Q D G I Inc Act top i₀ one S

include S in
theorem no_elementary_measure_ultrapower_of_original_geometry {K : A}
    (F : Set P₀) (hF : GenericOver (obligations B₀) F)
    (W : WModelOfZF (genericMem B₀ F hF))
    (swap : SwapLaws R M Q D G I Inc Act top i₀ one S K)
    (H : LiteralGroupLaws R M Q G I Inc Act)
    (hCombine : PortableSlice.MeetSupports R M G I Inc)
    (strictCofinal : ∀ i, R i K → ∃ a, R a D ∧ R i a)
    (rowsNonempty : ∀ a, R a D → R zero a)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (hK : CodedInitial (genericMem B₀ F hF) W (classOf B₀ F hF (ck K)))
    (hω : genericMem B₀ F hF (InternalOmega.omega (genericMem B₀ F hF) W) (classOf B₀ F hF (ck K))) :
    ∀ U (hU : CompleteMeasure (genericMem B₀ F hF) W (classOf B₀ F hF (ck K)) U),
      ¬ Spector.DiagonalElementary
        (sourceClosure (genericMem B₀ F hF) W (classOf B₀ F hF (ck K)) (actual_internal_rank_bounds (genericMem B₀ F hF) W))
        (measure (genericMem B₀ F hF) W (classOf B₀ F hF (ck K)) hU) := by
  let V := genericMem B₀ F hF
  let val := classOf B₀ F hF
  obtain ⟨B,hB⟩ := exists_native_flatFamily R M Q D G I Inc Act top i₀ one S hCombine F hF W meet
  let κ := val (ck K)
  have cover := literalCheck_eval_members R M Q G I Inc Act top S.topCondition S.topLargest
    i₀ S.seedIn S.topFixed F hF meet
  have paddedTotal (i : GenericModel B₀ F hF) (hi : V i κ) :
      ∃ a x, V i a ∧ V (pair V W a x) B := by
    obtain ⟨j,hj,rfl⟩ := (cover K i).1 hi
    obtain ⟨a,ha,hja⟩ := strictCofinal j hj
    let ξ : {x : A // R x a} := ⟨zero,rowsNonempty a ha⟩
    exact ⟨val (ck a),val (row a ha ξ),(cover a _).2 ⟨j,hja,rfl⟩,
      (hB _ _).2 ⟨a,ha,ξ,rfl,rfl⟩⟩
  intro U hU
  refine no_elementary_diagonal_of_no_unbounded_padded_choice V W hK hω hU paddedTotal ?_
  exact no_unbounded_padded_choice R M Q D G I Inc Act top i₀ one S F hF W swap
    (native_claim_covariance R M Q G I Inc Act H) meet B (fun a v => (hB a v).1)

#print axioms no_elementary_measure_ultrapower_of_original_geometry
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableCohen.Original31

