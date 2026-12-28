import KYPortableNativeLiftEndImages
import KYPortableTailEndAtoms

/-! Recover actual typed target conditions and hereditary children from
their ambient literal codes using the true chart end extension. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalFoundation InternalSeed
open KYGroundModel ZFSyntax GroundDischarge GroundHS
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section

universe u v w
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (e : EndExtension R S)

theorem native_target_condition {X : Type w} (Q G I Inc Act : A)
    (i : X ≃ Cond R nativeLanguage (nativeValues R M Q G I Inc Act)) (r : B) :
    S r (e.map Q) ↔ ∃ x, e.map (i x).val=r := by
  constructor
  · intro hr
    obtain ⟨p,hp,he⟩ := e.lift_member Q r hr
    let c : Cond R nativeLanguage (nativeValues R M Q G I Inc Act) := ⟨p,hp⟩
    exact ⟨i.symm c, (congrArg (fun p => e.map p.val) (i.apply_symm_apply c)).trans he⟩
  · rintro ⟨x,rfl⟩
    exact (e.mem_iff _ _).2 (i x).property

include N in
theorem native_target_child_of_pair (Q G I Inc Act : A)
    (p : Cond R nativeLanguage (nativeValues R M Q G I Inc Act))
    (b : HSCode R nativeLanguage (nativeValues R M Q G I Inc Act)) (c : B)
    (edge : S (pair S N (e.map p.val) c) (e.map b.val)) :
    ∃ d : HSCode R nativeLanguage (nativeValues R M Q G I Inc Act), e.map d.val=c := by
  obtain ⟨q,y,hqp,hyc,he⟩ := end_pair_children R S M N e b.val edge
  have eq : q=p.val := e.map.injective hqp
  have h : R (pair R M p.val y) b.val := eq ▸ he
  exact ⟨⟨y,native_HSCode_child R M Q G I Inc Act b y ⟨p.val,p.property,h⟩⟩,hyc⟩

theorem exists_literal_target_checks (Q G I Inc Act : A)
    (top : Cond R nativeLanguage (nativeValues R M Q G I Inc Act))
    (ι : A) (hi : R ι I)
    (fixed : ∀ x, R x G → PortableMove.CondMove R M Act x top.val top.val) :
    ∃ ck : A → HSCode R nativeLanguage (nativeValues R M Q G I Inc Act),
      ∀ a, PortableCheck.Check R top.val a (ck a).val := by
  let ck := PortableCheck.literalCheck R M Q G I Inc Act top.val top.property ι hi fixed
  exact ⟨ck,fun a =>
    PortableCheck.literalCheck_exact R M Q G I Inc Act top.val top.property ι hi fixed a⟩

#print axioms native_target_condition
#print axioms native_target_child_of_pair
#print axioms exists_literal_target_checks
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

