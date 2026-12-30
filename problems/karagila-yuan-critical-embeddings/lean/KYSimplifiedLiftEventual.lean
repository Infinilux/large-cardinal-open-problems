import KYPortableTailTargetEquality
import KYSimplifiedLiftGraphAtoms

/-! Exact eventual equality over the very same head filter F and its
literal product F×H. The root comparison is specialized to actual
internal atom tables, including proper target name pools. -/

set_option Elab.async false
set_option maxHeartbeats 1750000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax
open scoped Classical
attribute [local instance] memOrder

noncomputable section
universe u v w
variable {A : Type u} {TargetNames : Type v} {HeadNames : Type w}
variable (R : A → A → Prop) (M : WModelOfZF R)

theorem graph_same_head_eventual_equality
    (Q P T H L D C : A) (Z : Tags (A:=A))
    (fac : LiteralPresentation R Q (LiteralCond R P × LiteralCond R T))
    (hC : ∀ (p : LiteralCond R P) (t : LiteralCond R T) r,
      factorEdge R M C p.val t.val r ↔ r=fac.code (p,t))
    (hD : ChildClosed R M Q D)
    (projection : ∀ (q : LiteralCond R P × LiteralCond R T) p, R (pair R M (fac.code q) p) L ↔
      R q.2.val H ∧ p=q.1.val)
    (dir : ∀ {h t}, h∈highTrace R T H → t∈highTrace R T H →
      ∃ s∈highTrace R T H, s≤h ∧ s≤t)
    (up : ∀ {h t}, h∈highTrace R T H → h≤t → t∈highTrace R T H)
    (dec : TailAtomDecisions (literalKernel R M Q fac Z) (highTrace R T H) (fun a => R a D))
    (Bₜ : Frame (LiteralCond R P × LiteralCond R T) TargetNames)
    (Bₚ : Frame (LiteralCond R P) HeadNames)
    (tCode : TargetNames → A) (pCode : HeadNames → A)
    (slice : TargetNames → HeadNames)
    (exactSlice : ∀ a, Slice R M Q L (tCode a) (pCode (slice a)))
    (targetAtomic : ∀ q a b, Bₜ.eqF q a b ↔ Atom R M Q Z (fac.code q) (tCode a) (tCode b) Z.eq)
    (headAtomic : ∀ p a b, Bₚ.eqF p a b ↔ Atom R M P Z p.val (pCode a) (pCode b) Z.eq)
    (F : Set (LiteralCond R P)) (a b : TargetNames) (ha : R (tCode a) D) (hb : R (tCode b) D) :
    eventualEq Bₜ (F ×ˢ highTrace R T H) a b ↔ eventualEq Bₚ F (slice a) (slice b) := by
  have h := (graph_factor_atoms R M Q P T H L C Z fac hC D hD projection dir up dec
    (tCode a) (tCode b) ha hb).1
  have ha' := slice_unique R M (exactSlice a) (sliceFun_exact R M Q L (tCode a))
  have hb' := slice_unique R M (exactSlice b) (sliceFun_exact R M Q L (tCode b))
  have edge (p : LiteralCond R P) :
      Proj (highTrace R T H) (fun q t => Bₜ.eqF (q,t) a b) p ↔ Bₚ.eqF p (slice a) (slice b) := by
    refine (exists_congr fun t => Iff.rfl.and (targetAtomic (p,t) a b)).trans ?_
    refine (h p).trans ?_
    rw [headAtomic p (slice a) (slice b),ha',hb']
    rfl
  constructor
  · rintro ⟨⟨p,t⟩,⟨hp,ht⟩,he⟩
    exact ⟨p,hp,(edge p).mp ⟨t,ht,he⟩⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨t,ht,ht'⟩ := (edge p).mpr he
    exact ⟨(p,t),⟨hp,ht⟩,ht'⟩

section End
universe x
variable {B : Type x} (S : B → B → Prop) (N : WModelOfZF S)
variable (j : EndExtension R S)
local notation "e" => j.map

theorem same_head_eventual_of_graph_target_generic
    (P Q T C : A) (H L : B) (Z : Tags (A:=A))
    (fac : LiteralPresentation S (e Q) (LiteralCond S (e P) × LiteralCond S (e T)))
    (hC : ∀ (q : LiteralCond S (e P)) (s : LiteralCond S (e T)) r,
      factorEdge S N (e C) q.val s.val r ↔ r=fac.code (q,s))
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
  exact graph_same_head_eventual_equality S N (e Q) (e P) (e T) H L (e d) (e C) (endTags R S j Z)
    fac hC (end_childClosed R S M N j Q d hd) projection dir up
    (target_graph_tailAtomDecisions R M S N j P Q T C d H Z fac hC generic)
    Bₜ Bₚ (e ∘ tCode) pCode slice exactSlice targetAbs headAtomic F a b
    ((j.mem_iff _ _).mpr ha) ((j.mem_iff _ _).mpr hb)

#print axioms graph_same_head_eventual_equality
#print axioms same_head_eventual_of_graph_target_generic
end End
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
