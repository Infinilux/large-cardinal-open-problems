import KYSimplifiedLiftAmenableCore
import KYPortableSliceAmenability

/-! The owned graph layer of the simplified lifting theorem. The
coherent evaluation is deliberately named as a semantic input: proving
it from the product generic belongs to the pairing layer, not to this
construction of actual bounded graphs. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalFoundation InternalSeed KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
universe u v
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

def CoherentPartialEvaluation (J₀ : A → A) (L : A)
    (F : Set P₀) (f : GenericOver (obligations BP) F)
    (k : GenericModel BP F f → GenericModel BP F f) : Prop :=
  ∀ a b : A₀, Slice R M (J₀ Q) L (J₀ a.val) b.val →
    classOf BP F f b=k (classOf BP F f a)

include N elem in
/-- A ground-owned restriction of the elementary diagonal and coherent
partial interpretation determine a W-owned restriction on every W set.
The local HS and equivariance conditions are *proved* from the abstract
projection data. No ultrapower, special support system, global set of
names, or power-set closure is assumed. -/
theorem coherent_partial_evaluation_owned
    (jOwned : GroundOwnsRestrictions R M J)
    (ht : R top Q) (htop : ∀ p, R p Q → le R p top)
    (fixedTop : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
    (hSupp : PortableSlice.MeetSupports R M G I Inc)
    (F : Set P₀) (f : GenericOver (obligations BP) F)
    (meet : ∀ D, (∀ p : P₀, ∃ q≤p, R q.val D) → ∃ q∈F, R q.val D)
    (MW : WModelOfZF (genericMem BP F f)) (π : A)
    (typed : TypedProjection R M (J Q) Q π)
    (supports : SupportProjection R M (J Q) Q π (J G) (J I) (J Inc) (J Act) G I Inc Act)
    (diagonal : ∀ g, R g G → DiagonalProjection R M (J Q) Q π (J Act) Act (J g) g)
    (map : GenericModel BP F f → GenericModel BP F f)
    (agree : CoherentPartialEvaluation R M Q G I Inc Act J π F f map) :
    ∀ D, ∃ w, ∀ a b, InternalSeed.Edge (genericMem BP F f) MW w a b ↔
      genericMem BP F f a D ∧ b=map a := by
  intro D
  obtain ⟨root,hroot⟩ := Quotient.exists_rep D
  change classOf BP F f root=D at hroot
  subst D
  have rootHS := (PortableSlice.native_iff_closedHS R M Q G I Inc Act _).1 root.property
  have labels (r : A) (hr : R r root.val) : ∃ p, R p Q ∧ ∃ a, r=pair R M p a := by
    obtain ⟨p,a,hp,he⟩ := PortableMove.proper_label R M
      (PortableMove.proper_of_closedHS R M rootHS) r hr
    exact ⟨p,hp,a,he⟩
  obtain ⟨T,table,rows⟩ := owned_slice_table_of_ground_restriction R M Q (J Q)
    root.val π J jOwned labels
  have hs (p a b : A) (ha : R (pair R M p a) root.val)
      (hb : R (pair R M a b) T) : ClosedHS R M b Q G I Inc Act z₀ := by
    have hp := PortableSlice.labelled_entry R M table ha
    have hA := native_HSCode_child R M Q G I Inc Act root a ⟨p,hp,ha⟩
    have sourceHS := (PortableSlice.native_iff_closedHS R M Q G I Inc Act a).1 hA
    have targetHS := represented_diagonal_HS R M S N e j elem a Q G I Inc Act sourceHS
    exact slice_closedHS R M (J Q) Q π (J G) (J I) (J Inc) (J Act) G I Inc Act z₀
      (J a) typed supports targetHS b ((rows a b).1 hb).2
  have equiv (g : A) (hg : R g G) :
      PortableSlice.EquivariantRows R M Q Act z₀ root.val T g := by
    intro p p' a a' b b' _ _ hb hb' hm
    have hm' := (represented_diagonal_moves R M S N e j elem Q Act g a a').2 hm
    exact slice_move_commutes R M (J Q) Q π (J Act) Act (J g) g z₀ (J a)
      typed (diagonal g hg) (J a') b b' hm' ((rows a b).1 hb).2 ((rows a' b').1 hb').2
  exact PortableSlice.exists_owned_image_graph R M Q G I Inc Act top ht htop fixedTop hSupp
    F f meet MW root T table hs equiv map (fun _ _ a b _ hb =>
      agree a b ((rows a.val b.val).1 hb).2)

#print axioms coherent_partial_evaluation_owned
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
