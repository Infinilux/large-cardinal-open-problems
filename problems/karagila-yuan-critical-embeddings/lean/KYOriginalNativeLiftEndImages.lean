import KYPortableNativeLiftedSeedCut
import KYPortableSameHeadAmenable
import KYPortableSameHeadImageMove
import KYPortableTailQuotientEnd

/-! The actual sliced quotient supplies both the end extension and the
same-source owned image graphs consumed by the positive witness.
The graph query is the original ground chart diagonal formula. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail.OriginalPair
open InternalLos InternalZF InternalFoundation InternalSeed PortableMove
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open KYForcingNames.Atomic (GenericOver)
open KYGroundModel.PortableMeasure (CompleteMeasure)
open PortableEaston PortableGroundUltrapower
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1900000
noncomputable section

universe u v w
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)
variable {K U : A} (Q G I Inc Act : A)
variable (C : PortableCandidate.Certificate R M K U)
local notation "zero" => InternalOmega.zero R M
local notation "vP" => nativeValues R M Q G I Inc Act
local notation "P" => Cond R nativeLanguage vP
local notation "HP" => HSCode R nativeLanguage vP
local notation "BP" => codeFrame R nativeLanguage vP (native_code_laws R M Q G I Inc Act)
local instance : Preorder P := codePreorder R nativeLanguage vP (native_code_laws R M Q G I Inc Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,zero])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩
local notation "QT" => ChartTarget (K:=K) (U:=U) R
local notation "QTmem" => (FiniteRowTransfer.On (N:=FiniteRowTransfer.Range R K U) R)
local notation "j₀" => PortableCandidate.diagonalMap R M C
local notation "inc" => chartTarget_inclusion R M (K:=K) (U:=U)

theorem native_end_and_owned_images {T : Type v} {Y : Type w} [Preorder T]
    (hU : CompleteMeasure R M K U) (hκ : CodedOrdinal R K)
    (hω : R (InternalOmega.omega R M) K)
    (orbit : OrbitAction R M Q G I Inc Act zero)
    (meetSupports : PortableSlice.MeetSupports R M G I Inc)
    (BQ : Frame (P × T) Y) (F : Set P) (H : Set T)
    (f : GenericOver (obligations BP) F) (g : GenericOver (obligations BQ) (F ×ˢ H))
    (lift : SameHeadLift BP BQ F H) (meet : PortableBucket.MeetsGround R M Q G I Inc Act F)
    (ZFP : WModelOfZF (genericMem BP F f))
    (p : P × T → QT) (nq : Y → QT)
    (reads : RootReader QTmem (chartTarget_ZF R M C) BQ (F ×ˢ H) g p nq)
    (projection : A)
    (tgtCond : ∀ r, R r (j₀ Q).val ↔ ∃ x, (p x).val=r)
    (survive : ∀ (j : P × T) (i : P), R (pair R M (p j).val i.val) projection → (j∈F ×ˢ H ↔ i∈F))
    (projTotal : ∀ j∈F ×ˢ H, ∃ i : P, R (pair R M (p j).val i.val) projection)
    (tgtChildren : ∀ (j : P × T) (c : A) (b : Y),
      R (pair R M (p j).val c) (nq b).val → ∃ d, (nq d).val=c)
    (typed : TypedProjection R M (j₀ Q).val Q projection)
    (slice : Y → HP)
    (sliceExact : ∀ b, Slice R M (j₀ Q).val projection (nq b).val (slice b).val)
    (hEq : ∀ a b, eventualEq BQ (F ×ˢ H) a b ↔ eventualEq BP F (slice a) (slice b))
    (names : ∀ a, nq (lift.names a)=j₀ a.val)
    (diag : ∀ x, R x G → DiagonalProjection R M (j₀ Q).val Q projection
      (j₀ Act).val Act (j₀ x).val x) :
    ∃ e : EndExtension (genericMem BQ (F ×ˢ H) g) (genericMem BP F f),
      ∀ d : GenericModel BP F f, ∃ L, ∀ a b,
        Edge (genericMem BP F f) ZFP L a b ↔ genericMem BP F f a d ∧
          b=e.map (actualLiftQuotient BP BQ F H f g lift a) := by
  let N := chartTarget_ZF R M C
  have src : RootReader R M BP F f Subtype.val Subtype.val := by
    refine ⟨fun z a => ?_⟩
    exact root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,zero] a
      (fun q b h => native_HSCode_child R M Q G I Inc Act a b ⟨q.val,q.property,h⟩) F f meet z
  have tgt : RootReader R M BQ (F ×ˢ H) g (Subtype.val ∘ p) (Subtype.val ∘ nq) := by
    refine ⟨fun z a => (reads.mem z a).trans ?_⟩
    constructor
    · rintro ⟨q,hq,b,hb,e⟩
      exact ⟨q,hq,b,(EndExtension.edge_iff QTmem R inc N M (nq a) (p q) (nq b)).2 hb,e⟩
    · rintro ⟨q,hq,b,hb,e⟩
      exact ⟨q,hq,b,(EndExtension.edge_iff QTmem R inc N M (nq a) (p q) (nq b)).1 hb,e⟩
  let emb := sliced_endExtension R M BP BQ F (F ×ˢ H) f g (j₀ Q).val projection
    Subtype.val (Subtype.val ∘ p) Subtype.val (Subtype.val ∘ nq)
    Subtype.val_injective tgtCond src tgt survive projTotal tgtChildren slice sliceExact hEq
  refine ⟨emb,?_⟩
  intro d
  obtain ⟨root,hroot⟩ := Quotient.exists_rep d
  change classOf BP F f root=d at hroot
  subst d
  have hZero : R zero K := hκ.1 zero (InternalOmega.omega R M)
    (InternalOmega.omega_inductive R M).1 hω
  have fixed := actual_diagonal_literal_below R M hU C hκ zero hZero
  have jm : Elementary R QTmem j₀ := by
    intro n φ ρ
    exact PortableCandidate.diagonal_elementary_native R M C φ ρ
  exact named_lift_amenability R M Q G I Inc Act zero orbit.topCondition orbit.topLargest
    orbit.topFixed meetSupports F f meet ZFP H BQ g lift
    (j₀ Q).val (j₀ Act).val projection (Subtype.val ∘ nq) typed slice sliceExact hEq root
    (GlobalUltrapowerSentence.diagonalAt 2 3 1 0) ![K,U] (fun a => (j₀ a).val)
    (fun a => congrArg Subtype.val (names a))
    (fun a _ b => (PortableCandidate.diagonalMap_agreement R M C 2 3 1 0
      (extend b (extend a ![K,U])) rfl rfl).trans eq_comm)
    (fun x hx => ⟨(j₀ x).val,diag x hx,fun a b _ _ hm => by
      have h := (ground_image_moves QTmem R N M inc j₀ jm Q Act x zero a b).2 hm
      change PortableMove.Moves R M (j₀ Q).val (j₀ Act).val (j₀ x).val (j₀ zero).val
        (j₀ a).val (j₀ b).val at h
      exact fixed ▸ h⟩)

#print axioms native_end_and_owned_images
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail.OriginalPair


