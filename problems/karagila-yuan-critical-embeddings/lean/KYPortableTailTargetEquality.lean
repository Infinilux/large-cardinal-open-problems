import KYPortableTailDecisionNative

/-! The exact same-head paired equality, using real target atom
queries and ordinary target genericity. Neither a tail-decision family
nor absoluteness of atomic interpretation is an assumption. -/

set_option Elab.async false
set_option maxHeartbeats 1750000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax
open scoped Classical
attribute [local instance] memOrder

noncomputable section
universe u v w x
variable {A : Type u} {B : Type v} {TargetNames : Type w} {HeadNames : Type x}
variable (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

def targetCondition (Q : A) (q : LiteralCond S (e Q)) : LiteralCond R Q :=
  ⟨Classical.choose (j.lift_member Q q.val q.property),
    (Classical.choose_spec (j.lift_member Q q.val q.property)).1⟩

theorem targetCondition_map (Q : A) (q : LiteralCond S (e Q)) :
    e (targetCondition R S j Q q).val=q.val :=
  (Classical.choose_spec (j.lift_member Q q.val q.property)).2

theorem same_head_eventual_of_target_generic
    (P Q T : A) (H L : B) (Z : Tags (A:=A))
    (fac : LiteralPresentation S (e Q) (LiteralCond S (e P) × LiteralCond S (e T)))
    (literal : ∀ (q : LiteralCond S (e P)) (s : LiteralCond S (e T)), fac.code (q,s)=union S N q.val s.val)
    (projection : ∀ (q : LiteralCond S (e P) × LiteralCond S (e T)) p, S (pair S N (fac.code q) p) L ↔
      S q.2.val H ∧ p=q.1.val)
    (generic : ∀ D : A, (∀ t, R t T → ∃ s, R s T ∧ le R s t ∧ R s D) →
      ∃ h, R h T ∧ S (e h) H ∧ R h D)
    (dir : ∀ {h t}, h∈highTrace S (e T) H → t∈highTrace S (e T) H →
      ∃ s∈highTrace S (e T) H, s≤h ∧ s≤t)
    (up : ∀ {h t}, h∈highTrace S (e T) H → h≤t → t∈highTrace S (e T) H)
    (Bₜ : Frame (LiteralCond S (e P) × LiteralCond S (e T)) TargetNames)
    (Bₚ : Frame (LiteralCond S (e P)) HeadNames)
    (tCode : TargetNames → A) (pCode : HeadNames → B)
    (slice : TargetNames → HeadNames)
    (exactSlice : ∀ a, Slice S N (e Q) L (e (tCode a)) (pCode (slice a)))
    (targetAtomic : ∀ q a b, Bₜ.eqF q a b ↔ Atom R M Q Z
      (targetCondition R S j Q ⟨fac.code q,fac.typed S q⟩).val (tCode a) (tCode b) Z.eq)
    (headAtomic : ∀ p a b, Bₚ.eqF p a b ↔ Atom S N (e P) (endTags R S j Z) p.val
      (pCode a) (pCode b) (e Z.eq))
    (F : Set (LiteralCond S (e P))) (a b : TargetNames) :
    eventualEq Bₜ (F ×ˢ highTrace S (e T) H) a b ↔ eventualEq Bₚ F (slice a) (slice b) := by
  obtain ⟨d,hd,ha,hb⟩ := childCover_of_ZF R M Q (tCode a) (tCode b)
  have targetAbs (q : LiteralCond S (e P) × LiteralCond S (e T)) (x y : TargetNames) :
      Bₜ.eqF q x y ↔ Atom S N (e Q) (endTags R S j Z) (fac.code q) (e (tCode x)) (e (tCode y)) (e Z.eq) := by
    let p := targetCondition R S j Q ⟨fac.code q,fac.typed S q⟩
    have h := end_atom_iff R S M N j Z Q p.val (tCode x) (tCode y) Z.eq p.property
      ((mem_tagSet R M Z _).mpr (.inl rfl))
    rw [targetCondition_map R S j Q ⟨fac.code q,fac.typed S q⟩] at h
    exact (targetAtomic q x y).trans h.symm
  exact literal_same_head_eventual_equality S N (e Q) (e P) (e T) H L (e d) (endTags R S j Z)
    fac literal (end_childClosed R S M N j Q d hd) projection dir up
    (actual_target_tailAtomDecisions R M S N j P Q T d H Z fac literal generic)
    Bₜ Bₚ (e ∘ tCode) pCode slice exactSlice targetAbs headAtomic F a b
    ((j.mem_iff _ _).mpr ha) ((j.mem_iff _ _).mpr hb)

#print axioms same_head_eventual_of_target_generic
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

