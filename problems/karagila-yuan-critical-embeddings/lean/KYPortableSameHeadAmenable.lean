import KYPortableSameHeadCompiled
import KYPortableSliceAmenability

/-! Same-W amenability for the actual lifted quotient map. Its value
code is the canonical sliced quotient map, whose well-definedness is
filled by the actual paired eventual-equality theorem. The image table
and graph name are constructed by internal Replacement. -/

set_option Elab.async false
set_option maxHeartbeats 2300000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation InternalSeed KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

noncomputable section
universe u v w
variable {A : Type u} {T : Type v} {B : Type w} [Preorder T]
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (Q G I C Act top : A)
local notation "zero" => InternalOmega.zero R M
local notation "d" => nativeValues R M Q G I C Act
local notation "P₀" => Cond R nativeLanguage d
local notation "A₀" => HSCode R nativeLanguage d
local instance : Fact (CodeLaws R (codeLanguage nativeHSGuard)
    (codeValues Q (canonicalTags R M) ![G,I,C,Act,zero])) := ⟨native_code_laws R M Q G I C Act⟩
local notation "X" => codeFrame R nativeLanguage d (native_code_laws R M Q G I C Act)
local instance : Preorder P₀ := codePreorder R nativeLanguage d (native_code_laws R M Q G I C Act)

theorem named_lift_amenability
    (ht : R top Q) (hTop : ∀ p, R p Q → le R p top)
    (hFix : ∀ g, R g G → PortableMove.CondMove R M Act g top top)
    (hSupport : PortableSlice.MeetSupports R M G I C)
    (F : Set P₀) (hF : GenericOver (obligations X) F)
    (meet : ∀ y : A, (∀ p : P₀, ∃ q≤p, R q.val y) → ∃ q∈F, R q.val y)
    (ZFV : WModelOfZF (genericMem X F hF))
    (H : Set T) (Y : Frame (P₀ × T) B) (hG : GenericOver (obligations Y) (F ×ˢ H))
    (J : SameHeadLift X Y F H)
    (tgtQ tgtAct projection : A) (tgtCode : B → A)
    (projTyped : TypedProjection R M tgtQ Q projection)
    (slice : B → A₀) (sliceExact : ∀ b, Slice R M tgtQ projection (tgtCode b) (slice b).val)
    (hEq : ∀ a b, eventualEq Y (F ×ˢ H) a b ↔ eventualEq X F (slice a) (slice b))
    (root : A₀) {n : ℕ} (imageQuery : Formula (n+2)) (ρ : Fin n → A)
    (image : A → A) (readsImage : ∀ a : A₀, tgtCode (J.names a)=image a.val)
    (imageExact : ∀ a, child R M Q a root.val →
      ∀ b, realize R imageQuery (extend b (extend a ρ)) ↔ b=image a)
    (imageMove : ∀ g, R g G → ∃ h,
      DiagonalProjection R M tgtQ Q projection tgtAct Act h g ∧
        ∀ a a', child R M Q a root.val → child R M Q a' root.val →
          PortableMove.Moves R M Q Act g zero a a' →
            PortableMove.Moves R M tgtQ tgtAct h zero (image a) (image a')) :
    ∃ w : GenericModel X F hF, ∀ a b,
      InternalSeed.Edge (genericMem X F hF) ZFV w a b ↔
        genericMem X F hF a (classOf X F hF root) ∧
          b=evalSlice X Y F (F ×ˢ H) hF hG slice (fun u v => (hEq u v).mp)
            (actualLiftQuotient X Y F H hF hG J a) := by
  let rootHS := (PortableSlice.native_iff_closedHS R M Q G I C Act _).mp root.property
  have labels (e : A) (he : R e root.val) : ∃ p, R p Q ∧ ∃ a, e=pair R M p a := by
    obtain ⟨p,a,hp,hE⟩ := PortableMove.proper_label R M
      (PortableMove.proper_of_closedHS R M rootHS) e he
    exact ⟨p,hp,a,hE⟩
  obtain ⟨L,tab,rows⟩ := compose_to_owned_table R M Q tgtQ root.val projection labels imageQuery ρ image imageExact
  have hS (p a b : A) (ha : R (pair R M p a) root.val) (hb : R (pair R M a b) L) :
      ClosedHS R M b Q G I C Act zero := by
    have hp := PortableSlice.labelled_entry R M tab ha
    let x : A₀ := ⟨a,native_HSCode_child R M Q G I C Act root a ⟨p,hp,ha⟩⟩
    have hx := (readsImage x) ▸ sliceExact (J.names x)
    have eq := slice_unique R M ((rows a b).mp hb).2 hx
    exact eq.symm ▸
      (PortableSlice.native_iff_closedHS R M Q G I C Act _).mp (slice (J.names x)).property
  have hAction (g : A) (hg : R g G) :
      PortableSlice.EquivariantRows R M Q Act zero root.val L g := by
    obtain ⟨h,diag,hMove⟩ := imageMove g hg
    intro p p' a a' b b' ha ha' hb hb' hm
    obtain ⟨hc,bs⟩ := (rows a b).mp hb
    obtain ⟨hd,bs'⟩ := (rows a' b').mp hb'
    exact slice_move_commutes R M tgtQ Q projection tgtAct Act h g zero (image a) projTyped diag
      (image a') b b' (hMove a a' hc hd hm) bs bs'
  let E := actualLiftQuotient X Y F H hF hG J
  let code := evalSlice X Y F (F ×ˢ H) hF hG slice (fun u v => (hEq u v).mp)
  exact PortableSlice.exists_owned_image_graph R M Q G I C Act top ht hTop hFix hSupport F hF meet ZFV
    root L tab hS hAction (code ∘ E) (fun p _ a b _ hB => by
      have hs := (readsImage a) ▸ sliceExact (J.names a)
      have eq := slice_unique R M ((rows a.val b.val).mp hB).2 hs
      exact (congrArg (classOf X F hF) (Subtype.ext eq)).trans
        (lift_values_via_exact_slice X Y F H hF hG J slice hEq a).symm)

#print axioms named_lift_amenability
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

