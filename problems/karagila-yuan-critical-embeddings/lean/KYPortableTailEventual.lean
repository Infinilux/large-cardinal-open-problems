import KYPortableTailNativeSyntax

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

theorem literal_same_head_eventual_equality
    (Q P T H L D : A) (Z : Tags (A:=A))
    (fac : LiteralPresentation R Q (LiteralCond R P × LiteralCond R T))
    (literal : ∀ (p : LiteralCond R P) (t : LiteralCond R T), fac.code (p,t)=union R M p.val t.val)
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
  have h := (literal_factor_atoms R M Q P T H L Z fac literal D hD projection dir up dec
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

#print axioms literal_same_head_eventual_equality
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

