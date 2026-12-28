import KYPortableNativeActualPairing
import KYPortableNativeLiftEndImages
import KYPortableSameHeadTargetBasics
import KYOriginal33LiteralRank
import KYOriginal33RankPositive

namespace KYGroundModel

open KaragilaYuan.InternalLos
open KaragilaYuan.SyntacticForcingModel.InternalSeed
open KaragilaYuan.SyntacticForcingModel.InternalZF KaragilaYuan.SyntacticForcingModel

universe u

structure Rank33Map {A : Type u} (R : A → A → Prop) (κ D T G : A)
    (e : {x : A // R x D} → {x : A // R x T}) : Prop where
  transitive : InternalTransitive R T
  elem : Elementary (FiniteRowTransfer.On R) (FiniteRowTransfer.On R) e
  graph : ∀ (x : {x : A // R x D}) y, FiniteRowTransfer.Edge R G x.val y ↔ y=(e x).val
  entries : ∀ p, R p G → ∃ x : {x : A // R x D}, FiniteRowTransfer.NativePair R p x.val (e x).val
  fixes : ∀ x, R x.val κ → (e x).val=x.val
  moves : ∃ hk : R κ D, R κ (e ⟨κ,hk⟩).val ∧ FiniteRowTransfer.NativeOrdinal R (e ⟨κ,hk⟩).val

/-- Semantic rank statement using every external standard formula.
This does not assert an internal Tarski table for nonstandard syntax. -/
def Semantic33At {A : Type u} (R : A → A → Prop) (W : ZFSyntax.WModelOfZF R) (κ : A) : Prop :=
  ∃ D : A, HierarchyStage R W (InternalOmega.succ R W κ) D ∧
    (∃ (T G : A) (e : {x : A // R x D} → {x : A // R x T}), Rank33Map R κ D T G e) ∧
    ∀ (T G : A) (e : {x : A // R x D} → {x : A // R x T}), Rank33Map R κ D T G e →
      ¬ FiniteRowTransfer.ClosedAt R (fun x => R x T) (InternalOmega.omega R W)

end KYGroundModel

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
theorem actual_paired_semantic_rank33
    (hCut : ∀ a L, FiniteRowTransfer.Edge R CC a L → R L K)
    (hU : CompleteMeasure R M K U) (hN : PressesDown R M K U)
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
    Semantic33At (genericMem BP F f) W (classOf BP F f (X.checkName R M K)) := by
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
  let V := genericMem BP F f
  let RQ := genericMem target (F ×ˢ Ht) g
  let k := classOf BP F f (X.checkName R M K)
  let l := actualLiftQuotient BP target F Ht f g lift
  obtain ⟨ord,_⟩ := ActualSource.checked_kappa_ordinal_omega R M X F f meet W
  obtain ⟨cutIn,cut⟩ := checked_seed_of_native_lift R M X C hU hN seed₀
    target F Ht f g lift meet (Subtype.val ∘ i') Subtype.val reads v hv hvEq
    Subtype.val_injective cq check names
  have EL : Elementary V RQ l := by
    intro n φ ρ
    exact exact_elementary_lift BP target F Ht f g lift φ ρ
  obtain ⟨Y,T,G,hy,ht,b,hEl,hGraph,hEntries,hfix,hmove⟩ :=
    owned_semantic_rank_embedding V W RQ WT e l EL ord cutIn cut images
  refine ⟨Y,hy,⟨T,G,b,ht,hEl,hGraph,hEntries,hfix,hmove⟩,?_⟩
  intro N graph emb proof
  exact PortableCohen.native_no_countableClosure_literalRank R M X.Q CC D zero X.G Ω X.Inc X.Act
    (InternalOmega.succ R M zero) zero Ω zero K (ActualSource.familyActions R M X) rfl
    (fun n => ⟨InternalOmega.succ R M n.val,(ActualSource.selectorActions R M X) n.val n.property⟩)
    (ActualSource.orbitAction R M X) (ActualSource.literalGroup R M X)
    (ActualSource.localSwapPool R M X) (ActualSource.differentBlockPool R M X)
    zero (ActualSource.identity_mem R M X) (ActualSource.identity_acts R M X)
    (fun n g hg => (ActualSource.tail_columns R M X) n.val n.property g hg)
    F f meet W X.geometry.omegaKappa X.geometry.below X.geometry.cofinal X.geometry.kappaInitial.1
    (fun a L he => by
      obtain ⟨_,_,_,_,h⟩ := X.geometry.stage a L he
      exact ⟨h.2.2.1,ActualSource.omega_cutoff R M X he,hCut a L he⟩)
    hy proof.transitive emb (fun test ρ h => (proof.elem test.formula ρ).2 h) proof.graph proof.fixes proof.moves

#print axioms actual_paired_semantic_rank33
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
