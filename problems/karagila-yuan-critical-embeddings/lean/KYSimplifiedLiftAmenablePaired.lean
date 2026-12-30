import KYSimplifiedLiftAmenable
import KYPortableTailQuotientEnd
import KYPortableSameHeadLift

/-! The general paired-product interface for bounded amenability.
All root-reader, eventual equality and projection obligations remain
explicit intermediate premises, independent of the ground-image proof. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalFoundation InternalSeed KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
universe u v w x
noncomputable section
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension S R)
variable (j : A → B) (elem : Elementary R S j)
variable (Q G I Inc Act top : A)
local notation "z₀" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I Inc Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local notation "BP" => codeFrame R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I Inc Act)
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,Inc,Act,z₀])) :=
  ⟨native_code_laws R M Q G I Inc Act⟩
local notation "J" => e.map ∘ j

variable {T : Type w} {X : Type x} [Preorder T]

theorem rootReader_in_ground
    (BT : Frame (P₀ × T) X) (F : Set P₀) (H : Set T)
    (fT : GenericOver (obligations BT) (F ×ˢ H))
    (p : P₀ × T → B) (a : X → B) (read : RootReader S N BT (F ×ˢ H) fT p a) :
    RootReader R M BT (F ×ˢ H) fT (e.map ∘ p) (e.map ∘ a) := by
  refine ⟨fun z r => (read.mem z r).trans ?_⟩
  constructor
  · rintro ⟨q,hq,b,hb,eq⟩
    exact ⟨q,hq,b,(e.edge_iff S R N M (a r) (p q) (a b)).2 hb,eq⟩
  · rintro ⟨q,hq,b,hb,eq⟩
    exact ⟨q,hq,b,(e.edge_iff S R N M (a r) (p q) (a b)).1 hb,eq⟩

include elem in
/-- Once the general paired evaluation has been proved, the diagonal
lift is elementary, its target has its actual transitive copy inside W,
and every restriction is an actual set in W. The output is not
conditional on an amenability or target-submodel certificate. -/
theorem paired_end_and_owned_restrictions
    (jOwned : GroundOwnsRestrictions R M J)
    (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
    (hSupp : PortableSlice.MeetSupports R M G I Inc)
    (BT : Frame (P₀ × T) X) (F : Set P₀) (H : Set T)
    (f : GenericOver (obligations BP) F)
    (fT : GenericOver (obligations BT) (F ×ˢ H))
    (meet : ∀ D, (∀ p : P₀, ∃ q≤p, R q.val D) → ∃ q∈F, R q.val D)
    (MW : WModelOfZF (genericMem BP F f))
    (lift : SameHeadLift BP BT F H)
    (p : P₀ × T → B) (a : X → B)
    (targetRead : RootReader S N BT (F ×ˢ H) fT p a)
    (π : A)
    (typed : TypedProjection R M (J Q) Q π)
    (supports : SupportProjection R M (J Q) Q π (J G) (J I) (J Inc) (J Act) G I Inc Act)
    (diagonal : ∀ g, R g G → DiagonalProjection R M (J Q) Q π (J Act) Act (J g) g)
    (conditions : ∀ r, R r (J Q) ↔ ∃ q, e.map (p q)=r)
    (survives : ∀ (q : P₀ × T) (h : P₀), R (pair R M (e.map (p q)) h.val) π → (q∈F ×ˢ H ↔ h∈F))
    (projTotal : ∀ q∈F ×ˢ H, ∃ h : P₀, R (pair R M (e.map (p q)) h.val) π)
    (children : ∀ (q : P₀ × T) (u : A) (b : X),
      R (pair R M (e.map (p q)) u) (e.map (a b)) → ∃ v, e.map (a v)=u)
    (slice : X → A₀)
    (sliceExact : ∀ b, Slice R M (J Q) π (e.map (a b)) (slice b).val)
    (hEq : ∀ b c, eventualEq BT (F ×ˢ H) b c ↔ eventualEq BP F (slice b) (slice c))
    (names : ∀ b : A₀, a (lift.names b)=j b.val) :
    let map := actualLiftQuotient BP BT F H f fT lift
    InternalSeed.Elementary (genericMem BP F f) (genericMem BT (F ×ˢ H) fT) map ∧
      ∃ ext : EndExtension (genericMem BT (F ×ˢ H) fT) (genericMem BP F f),
        ∀ D, ∃ w, ∀ x y, InternalSeed.Edge (genericMem BP F f) MW w x y ↔
          genericMem BP F f x D ∧ y=ext.map (map x) := by
  dsimp only
  let V := genericMem BP F f
  have source : RootReader R M BP F f Subtype.val Subtype.val := by
    refine ⟨fun z b => ?_⟩
    exact root_eval_atomic_ground R M nativeHSGuard Q (canonicalTags R M) ![G,I,Inc,Act,z₀] b
      (fun q c hc => native_HSCode_child R M Q G I Inc Act b c ⟨q.val,q.property,hc⟩) F f meet z
  have target := rootReader_in_ground R M S N e Q G I Inc Act BT F H fT p a targetRead
  let qext := sliced_endExtension R M BP BT F (F ×ˢ H) f fT (J Q) π
    Subtype.val (e.map ∘ p) Subtype.val (e.map ∘ a) Subtype.val_injective
    conditions source target survives projTotal children slice sliceExact hEq
  refine ⟨exact_elementary_lift BP BT F H f fT lift,qext,?_⟩
  let k := qext.map ∘ actualLiftQuotient BP BT F H f fT lift
  have coherent : CoherentPartialEvaluation R M Q G I Inc Act J π F f k := by
    intro b c hc
    have hs : Slice R M (J Q) π (J b.val) (slice (lift.names b)).val := by
      have h := sliceExact (lift.names b)
      rw [names b] at h
      exact h
    have eq : c=slice (lift.names b) := Subtype.ext (slice_unique R M hc hs)
    exact (congrArg (classOf BP F f) eq).trans
      (lift_values_via_exact_slice BP BT F H f fT lift slice hEq b).symm
  exact coherent_partial_evaluation_owned R M S N e j elem Q G I Inc Act top
    jOwned ht htop fixedTop hSupp F f meet MW π typed supports diagonal k coherent

#print axioms rootReader_in_ground
#print axioms paired_end_and_owned_restrictions
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
