import KYPortableNativeActualPairing
import KYPortableNativeExactPositive
import KYPortableSameHeadTargetBasics
import KYPortableActualSourceTarget

/-! The literal factor, its owned tail slice, and its exact paired
equality give the original Q4.2 sentence on the same head quotient.
No lift, target ZF proof, seed cut, amenability graph, or final positive
witness is passed as a premise. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax Q42Theory
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown NamedChoice)
open PortableEaston PortableGroundUltrapower
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 2400000
noncomputable section

universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D CC Cuts K U I : A} (X : ActualSource R M D CC Cuts K)
variable (C : PortableCandidate.Certificate R M K U)
local notation "Ω" => InternalOmega.omega R M
local notation "zero" => InternalOmega.zero R M
local notation "vP" => nativeValues R M X.Q X.G Ω X.Inc X.Act
local notation "P" => Cond R nativeLanguage vP
local notation "HP" => HSCode R nativeLanguage vP
local notation "BP" => codeFrame R nativeLanguage vP (native_code_laws R M X.Q X.G Ω X.Inc X.Act)
local instance : Preorder P := codePreorder R nativeLanguage vP (native_code_laws R M X.Q X.G Ω X.Inc X.Act)
local notation "QT" => ChartTarget (K:=K) (U:=U) R
local notation "rT" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
local notation "mT" => chartTarget_ZF R M C
local notation "j₀" => PortableCandidate.diagonalMap R M C
local notation "inc" => chartTarget_inclusion R M (K:=K) (U:=U)
local notation "vQ" => nativeValues rT mT (j₀ X.Q) (j₀ X.G) (j₀ Ω) (j₀ X.Inc) (j₀ X.Act)
local notation "Q" => Cond rT nativeLanguage vQ
local notation "HQ" => HSCode rT nativeLanguage vQ
local notation "BQ" => codeFrame rT nativeLanguage vQ
  (native_code_laws rT mT (j₀ X.Q) (j₀ X.G) (j₀ Ω) (j₀ X.Inc) (j₀ X.Act))
local instance : Preorder Q := codePreorder rT nativeLanguage vQ
  (native_code_laws rT mT (j₀ X.Q) (j₀ X.G) (j₀ Ω) (j₀ X.Inc) (j₀ X.Act))

variable (Head Tail : ChartTarget (K:=K) (U:=U) R) (headEq : Head.val=X.Q)
local notation "DHead" => LiteralCond rT Head
local notation "DTail" => LiteralCond rT Tail
local notation "paired" => actualNativeFactor R M rT mT inc j₀ X Head Tail headEq

include C headEq in
theorem actual_paired_Q42_runner
    (hU : CompleteMeasure R M K U) (hN : PressesDown R M K U) (AC : NamedChoice R M)
    (seed₀ : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (i : DHead × DTail ≃o Q)
    (literal : ∀ (p : DHead) (t : DTail), (i (p,t)).val=union rT mT p.val t.val)
    (fixHead : ∀ p, R p X.Q → (j₀ p).val=p)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : PortableBucket.MeetsGround R M X.Q X.G Ω X.Inc X.Act F)
    (W : WModelOfZF (genericMem BP F f))
    (H : A) (hH : OwnedForcingFilter R Tail.val H)
    (tailMeet : ∀ E, CodedDenseSubset rT Tail E → ∃ t, R t H ∧ R t E.val)
    (top : DTail) (hTop : top.val=InternalOmega.zero rT mT) (topIn : R top.val.val H)
    (projection : A)
    (typed : TypedProjection R M (j₀ X.Q).val X.Q projection)
    (projExact : ∀ (q : P × DTail) (p : A),
      R (pair R M (paired i q).val.val p) projection ↔ R q.2.val.val H ∧ p=q.1.val)
    (slice : HQ → HP)
    (sliceExact : ∀ b, Slice R M (j₀ X.Q).val projection b.val.val (slice b).val)
    (hEq : ∀ a b, eventualEq (reindexFrame BQ (paired i))
      (F ×ˢ {t : DTail | R t.val.val H}) a b ↔ eventualEq BP F (slice a) (slice b))
    (diag : ∀ x, R x X.G → DiagonalProjection R M (j₀ X.Q).val X.Q projection
      (j₀ X.Act).val X.Act (j₀ x).val x) :
    realize (genericMem BP F f) (GlobalUltrapowerSentence.PhiKY false) Axioms.emptyEnv := by
  let he : Elementary R rT j₀ := fun φ ρ => PortableCandidate.diagonal_elementary_native R M C φ ρ
  let i' := paired i
  let Ht : Set DTail := {t | R t.val.val H}
  let target := reindexFrame BQ i'
  obtain ⟨g,lift,reads,names⟩ := actual_paired_setup R M rT mT inc j₀ X Head Tail headEq
    he i literal fixHead F f meet H hH tailMeet top hTop topIn
  have read (z : P × DTail) (q : P) :
      R (pair R M (i' z).val.val q.val) projection ↔ z.2∈Ht ∧ q=z.1 := by
    exact (projExact z q.val).trans (Iff.rfl.and ⟨Subtype.ext,congrArg Subtype.val⟩)
  have survives (z : P × DTail) (q : P) (hq : R (pair R M (i' z).val.val q.val) projection) :
      z∈F ×ˢ Ht ↔ q∈F := by
    obtain ⟨ht,rfl⟩ := (read z q).1 hq
    exact ⟨fun h => h.1,fun h => ⟨h,ht⟩⟩
  have projTotal (z : P × DTail) (hz : z∈F ×ˢ Ht) :
      ∃ q : P, R (pair R M (i' z).val.val q.val) projection :=
    ⟨z.1,(read z z.1).2 ⟨hz.2,rfl⟩⟩
  have tgtCond := native_target_condition rT mT R inc (j₀ X.Q) (j₀ X.G)
    (j₀ Ω) (j₀ X.Inc) (j₀ X.Act) i'.toEquiv
  have tgtChild (z : P × DTail) (c : A) (b : HQ) (h : R (pair R M (i' z).val.val c) b.val.val) :
      ∃ d : HQ, d.val.val=c :=
    native_target_child_of_pair rT mT R M inc (j₀ X.Q) (j₀ X.G)
      (j₀ Ω) (j₀ X.Inc) (j₀ X.Act) (i' z) b c h
  obtain ⟨e,images⟩ := native_end_and_owned_images R M X C hU target F Ht f g lift meet W
    (Subtype.val ∘ i') Subtype.val reads projection tgtCond survives projTotal tgtChild
    typed slice sliceExact hEq names diag
  let u := actual_image_top R M rT mT j₀ he X
  have hMax (q : Q) : q≤u :=
    (native_head_le rT mT (j₀ X.Q) (j₀ X.G) (j₀ Ω) (j₀ X.Inc) (j₀ X.Act) q u).2
      (actual_image_top_largest R M rT mT j₀ he X q)
  let v := i'.symm u
  have hv := top_preimage_in_same_filter i' g u hMax
  have hvEq : (i' v).val=j₀ zero := congrArg Subtype.val (i'.apply_symm_apply u)
  let WT := sameHead_target_ZF BP target F Ht f g lift W
  obtain ⟨cq,checks⟩ := exists_actual_image_checks R M rT mT j₀ he X
  have check (y : QT) : PortableCheck.Check rT (i' v).val y (cq y).val := hvEq.symm ▸ checks y
  have pos := exact_positive_of_native_lift R M X C hU hN AC seed₀ target F Ht f g lift meet W WT
    (Subtype.val ∘ i') Subtype.val reads v hv hvEq Subtype.val_injective cq check names e images
  exact ActualSource.realizes_original_Q42 R M X F f meet W pos

#print axioms actual_paired_Q42_runner
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

