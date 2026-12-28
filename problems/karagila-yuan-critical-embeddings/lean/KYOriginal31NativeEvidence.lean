import KYOriginalRankLiftEvidence
import KYOriginalSection3Statements
import KYOriginalExactSystem
import KYOriginalPairedEquality
import KYOriginalNativeLiftEndImages
import KYOriginalNativeLiftedSeedCut
import KYOriginal31CriticalInitial
import KYOriginal31PureNegative
import KYOriginal33Paired

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail.OriginalPair
open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (CompleteMeasure PressesDown)
open PortableMove PortableEaston PortableEaston.Original PortableGroundUltrapower
open scoped Classical
attribute [local instance] memOrder
set_option Elab.async false
set_option maxHeartbeats 950000
noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {D Cuts K U I : A} (Y : ExactSystem R M D Cuts)
variable (C : PortableCandidate.Certificate R M K U)
local notation "zero" => InternalOmega.zero R M
local notation "Ω" => InternalOmega.omega R M
local notation "vP" => nativeValues R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
local notation "P" => Cond R nativeLanguage vP
local notation "HP" => HSCode R nativeLanguage vP
local notation "BP" => codeFrame R nativeLanguage vP
  (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local instance : Preorder P := codePreorder R nativeLanguage vP
  (native_code_laws R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act)
local notation "QT" => ChartTarget (K:=K) (U:=U) R
local notation "rT" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
local notation "mT" => chartTarget_ZF R M C
local notation "j₀" => PortableCandidate.diagonalMap R M C
local notation "inc" => chartTarget_inclusion R M (K:=K) (U:=U)
local notation "vQ" => nativeValues rT mT (j₀ Y.action.Q) (j₀ Y.action.G) (j₀ Y.I) (j₀ Y.Inc) (j₀ Y.action.Act)
local notation "Q" => Cond rT nativeLanguage vQ
local notation "HQ" => HSCode rT nativeLanguage vQ
local notation "BQ" => codeFrame rT nativeLanguage vQ
  (native_code_laws rT mT (j₀ Y.action.Q) (j₀ Y.action.G) (j₀ Y.I) (j₀ Y.Inc) (j₀ Y.action.Act))
local instance : Preorder Q := codePreorder rT nativeLanguage vQ
  (native_code_laws rT mT (j₀ Y.action.Q) (j₀ Y.action.G) (j₀ Y.I) (j₀ Y.Inc) (j₀ Y.action.Act))
variable (Head Tail : ChartTarget (K:=K) (U:=U) R) (headEq : Head.val=Y.action.Q)
local notation "DHead" => LiteralCond rT Head
local notation "DTail" => LiteralCond rT Tail
local notation "paired" => actualNativeFactor R M rT mT inc j₀ Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act Head Tail headEq

include C headEq in
theorem actual_paired_native_rank31_evidence
    (hκ : CodedInitial R M K) (hω : R Ω K)
    (below : sub R D K) (strictCofinal : ∀ b, R b K → ∃ a, R a D ∧ R b a)
    (hU : CompleteMeasure R M K U) (hN : PressesDown R M K U)
    (seed₀ : ChartIdentitySeed R M (K:=K) (U:=U) I)
    (i : DHead × DTail ≃o Q)
    (literal : ∀ (p : DHead) (t : DTail), (i (p,t)).val=union rT mT p.val t.val)
    (fixHead : ∀ p, R p Y.action.Q → (j₀ p).val=p)
    (F : Set P) (f : GenericOver (obligations BP) F)
    (meet : PortableBucket.MeetsGround R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act F)
    (W : WModelOfZF (genericMem BP F f))
    (H : A) (hH : OwnedForcingFilter R Tail.val H)
    (tailMeet : ∀ E, CodedDenseSubset rT Tail E → ∃ t, R t H ∧ R t E.val)
    (top : DTail) (hTop : top.val=InternalOmega.zero rT mT) (topIn : R top.val.val H)
    (projection : A)
    (typed : TypedProjection R M (j₀ Y.action.Q).val Y.action.Q projection)
    (projExact : ∀ (q : P × DTail) (p : A),
      R (pair R M (paired i q).val.val p) projection ↔ R q.2.val.val H ∧ p=q.1.val)
    (slice : HQ → HP)
    (sliceExact : ∀ b, Slice R M (j₀ Y.action.Q).val projection b.val.val (slice b).val)
    (hEq : ∀ a b, eventualEq (reindexFrame BQ (paired i))
      (F ×ˢ {t : DTail | R t.val.val H}) a b ↔ eventualEq BP F (slice a) (slice b))
    (diag : ∀ x, R x Y.action.G → DiagonalProjection R M (j₀ Y.action.Q).val Y.action.Q projection
      (j₀ Y.action.Act).val Y.action.Act (j₀ x).val x) :
    ∃ k, Nonempty (NativeRankLift (genericMem BP F f) W k) ∧
      ¬ realize (genericMem BP F f) (OriginalSection3.someMeasureWithChoiceAt (0 : Fin 1)) (fun _ => k) := by
  let he : Elementary R rT j₀ := fun φ ρ => PortableCandidate.diagonal_elementary_native R M C φ ρ
  let i' := paired i
  let orbit := Y.orbit R M
  let rs := Y.emptySupport R M
  let Ht : Set DTail := {t | R t.val.val H}
  let target := reindexFrame BQ i'
  obtain ⟨g,lift,reads,names⟩ := actual_paired_setup R M rT mT inc j₀
    Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act Head Tail headEq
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
  have tgtCond := native_target_condition rT mT R inc (j₀ Y.action.Q) (j₀ Y.action.G)
    (j₀ Y.I) (j₀ Y.Inc) (j₀ Y.action.Act) i'.toEquiv
  have tgtChild (z : P × DTail) (c : A) (b : HQ) (h : R (pair R M (i' z).val.val c) b.val.val) :
      ∃ d : HQ, d.val.val=c :=
    native_target_child_of_pair rT mT R M inc (j₀ Y.action.Q) (j₀ Y.action.G)
      (j₀ Y.I) (j₀ Y.Inc) (j₀ Y.action.Act) (i' z) b c h
  obtain ⟨e,images⟩ := native_end_and_owned_images R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act C
    hU hκ.1 hω orbit Y.commonSupport target F Ht f g lift meet W
    (Subtype.val ∘ i') Subtype.val reads projection tgtCond survives projTotal tgtChild
    typed slice sliceExact hEq names diag
  let u : Q := ⟨j₀ zero,(mem_map R rT j₀ he _ _).2 orbit.topCondition⟩
  have hMax (q : Q) : q≤u := by
    apply (native_head_le rT mT (j₀ Y.action.Q) (j₀ Y.action.G) (j₀ Y.I) (j₀ Y.Inc) (j₀ Y.action.Act) q u).2
    intro x hx
    have eq := elementary_image_zero R M rT mT j₀ he
    exact (InternalOmega.not_mem_zero rT mT x (eq ▸ hx)).elim
  let v := i'.symm u
  have hv := top_preimage_in_same_filter i' g u hMax
  have hvEq : (i' v).val=j₀ zero := congrArg Subtype.val (i'.apply_symm_apply u)
  let WT := sameHead_target_ZF BP target F Ht f g lift W
  obtain ⟨cq,checks⟩ := exists_literal_target_checks rT mT (j₀ Y.action.Q) (j₀ Y.action.G)
    (j₀ Y.I) (j₀ Y.Inc) (j₀ Y.action.Act) u (j₀ zero)
    ((mem_map R rT j₀ he _ _).2 rs)
    (all_fixes_top_image R M rT mT j₀ he Y.action.G Y.action.Act zero orbit.topFixed)
  have check (y : QT) : PortableCheck.Check rT (i' v).val y (cq y).val := hvEq.symm ▸ checks y
  let V := genericMem BP F f
  let RQ := genericMem target (F ×ˢ Ht) g
  let cp := PortableCheck.literalCheck R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    zero orbit.topCondition zero rs orbit.topFixed
  let k := classOf BP F f (cp K)
  let l := actualLiftQuotient BP target F Ht f g lift
  have cover := PortableCheck.literalCheck_eval_members R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act
    zero orbit.topCondition orbit.topLargest zero rs orbit.topFixed F f meet
  obtain ⟨ord,ωk⟩ := checked_index_ordinal_omega R M V W (classOf BP F f ∘ cp) cover hκ.1 hω
  obtain ⟨cutIn,cut⟩ := checked_seed_of_native_lift R M Y.action.Q Y.action.G Y.I Y.Inc Y.action.Act C
    orbit rs hU hN hκ hω seed₀
    target F Ht f g lift meet (Subtype.val ∘ i') Subtype.val reads v hv hvEq
    Subtype.val_injective cq check names
  have EL : Elementary V RQ l := by
    intro n φ ρ
    exact exact_elementary_lift BP target F Ht f g lift φ ρ
  let κL : NativeRankLift V W k :=
    ⟨_,RQ,WT,e,l,EL,ord,ωk,_,cutIn,cut,images⟩
  have kInitial := initial_of_owned_critical_cut V W RQ WT e l EL ord cutIn cut images
  have noChoice := Y.action.no_measure_choiceAt R M orbit rs F f W Y.keyRead Y.supportRead
    Y.incidenceRead Y.active Y.cut Y.cutPos hκ.1 ⟨Ω,hω⟩ below strictCofinal meet kInitial ωk
  refine ⟨k,⟨κL⟩,?_⟩
  change ¬ ∃ U', realize V (GlobalUltrapowerSentence.measureAt (1 : Fin 2) 0)
    (extend U' (fun _ : Fin 1 => k)) ∧
    realize V (UltrapowerChoiceSentence.choiceAt (1 : Fin 2) 0) (extend U' (fun _ : Fin 1 => k))
  rintro ⟨U',hU',hC⟩
  have m := (KYGroundModel.PortableMeasure.realize_measure V W 1 0 (extend U' (fun _ : Fin 1 => k))).1 hU'
  have hc := (PortableGroundUltrapower.realize_choiceAt_any V W 1 0 (extend U' (fun _ : Fin 1 => k))).1 hC
  exact noChoice U' m ((PortableGroundUltrapower.realize_choiceAt_any V W 0 1 ![k,U']).2 hc)

#print axioms actual_paired_native_rank31_evidence
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail.OriginalPair
