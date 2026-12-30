import KYPortableSameHeadImageMove
import KYSyntacticLiteralEastonSupport
import KYSyntacticLiteralEastonActionTable

/-! Diagonal factor action for the actual portable Easton row codes.
The image group has no moved entry at a high coordinate. It therefore
fixes each high condition, and its exact projection commutes with the
head action for the very same high trace. -/

set_option Elab.async false
set_option maxHeartbeats 2100000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax
open PortableEaston
open scoped Classical
attribute [local instance] memOrder

noncomputable section
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem conditionImage_union {g z p q r s : A}
    (hp : ConditionImage R M g z p q) (hr : ConditionImage R M g z r s) :
    ConditionImage R M g z (union R M p r) (union R M q s) := by
  intro x
  rw [mem_union R M, hp x, hr x]
  constructor
  · rintro (⟨y,hy,hM⟩|⟨y,hy,hM⟩)
    · exact ⟨y,(mem_union R M _ _ _).mpr (.inl hy),hM⟩
    · exact ⟨y,(mem_union R M _ _ _).mpr (.inr hy),hM⟩
  · rintro ⟨y,hy,hM⟩
    exact ((mem_union R M _ _ _).mp hy).elim (fun hy => .inl ⟨y,hy,hM⟩) (fun hy => .inr ⟨y,hy,hM⟩)

theorem fixed_high_rows (g z t : A)
    (inactive : ∀ x, R x t → ∃ a n i d b,
      x=PortableCohen.tuple R M a n i d b ∧ ¬ Active R M g a) :
    ConditionImage R M g z t t := by
  intro x
  constructor
  · intro hx
    obtain ⟨a,n,i,d,b,rfl,hNo⟩ := inactive x hx
    exact ⟨_,hx,(move_entry R M).mpr ⟨i,rfl,(rowValue_of_inactive R M hNo).mpr rfl⟩⟩
  · rintro ⟨y,hy,hm⟩
    obtain ⟨a,n,i,d,b,rfl,hNo⟩ := inactive y hy
    obtain ⟨j,rfl,hj⟩ := (move_entry R M).mp hm
    exact ((rowValue_of_inactive R M hNo).mp hj) ▸ hy

/-- A sparse literal image group whose active rows all lie below κ
fixes any condition consisting of literal entries at or above κ. -/
theorem fixed_high_at_cut (g z t κ : A)
    (lowGroup : ∀ a, Active R M g a → R a κ)
    (highEntries : ∀ x, R x t → ∃ a n i d b,
      x=PortableCohen.tuple R M a n i d b ∧ ¬ R a κ) :
    ConditionImage R M g z t t := by
  apply fixed_high_rows R M g z t
  intro x hx
  obtain ⟨a,n,i,d,b,he,hhi⟩ := highEntries x hx
  exact ⟨a,n,i,d,b,he,fun ha => hhi (lowGroup a ha)⟩

theorem literal_factor_diagonalProjection
    (P Q T H L sourceAct targetAct g h z : A)
    (fac : LiteralCond R P × LiteralCond R T ≃ LiteralCond R Q)
    (literal : ∀ p t, (fac (p,t)).val=union R M p.val t.val)
    (projExact : ∀ (q : LiteralCond R Q) p, R (pair R M q.val p) L ↔
      R (fac.symm q).2.val H ∧ p=(fac.symm q).1.val)
    (sourceTotal : PortableMove.CondTotal R M P sourceAct g)
    (targetUnique : PortableMove.CondUnique R M Q targetAct h)
    (sourceMove : ∀ p q, R p P → R q P → PortableMove.CondMove R M sourceAct g p q →
      ConditionImage R M h z p q)
    (targetMove : ∀ p q, R p Q → R q Q → ConditionImage R M h z p q →
      PortableMove.CondMove R M targetAct h p q)
    (highFixed : ∀ t, R t T → ConditionImage R M h z t t) :
    DiagonalProjection R M Q P L targetAct sourceAct h g := by
  intro q q' hq hq' hm
  let qq : LiteralCond R Q := ⟨q,hq⟩
  let qq' : LiteralCond R Q := ⟨q',hq'⟩
  let x := fac.symm qq
  obtain ⟨y,hy,hmY⟩ := sourceTotal x.1.val x.1.property
  let y' : LiteralCond R P := ⟨y,hy⟩
  let r := fac (y',x.2)
  have hqEq : q=union R M x.1.val x.2.val :=
    (congrArg Subtype.val (fac.apply_symm_apply qq)).symm.trans (literal x.1 x.2)
  have hImage : ConditionImage R M h z q r.val := by
    rw [hqEq]
    change ConditionImage R M h z (union R M x.1.val x.2.val) (fac (y',x.2)).val
    rw [literal]
    exact conditionImage_union R M (sourceMove _ _ x.1.property hy hmY)
      (highFixed _ x.2.property)
  have hmR := targetMove _ _ hq r.property hImage
  have eq : qq'=r := Subtype.ext (targetUnique q q' r.val hq hq' r.property hm hmR)
  have hSplit : fac.symm qq'=(y',x.2) :=
    (congrArg fac.symm eq).trans (fac.symm_apply_apply _)
  constructor
  · intro p hp
    obtain ⟨ht,he⟩ := (projExact qq p).mp hp
    refine ⟨y,(projExact qq' y).mpr ?_,he.symm ▸ hmY⟩
    rw [hSplit]
    exact ⟨ht,rfl⟩
  · intro p hp
    obtain ⟨ht,he⟩ := (projExact qq' p).mp hp
    rw [hSplit] at ht he
    exact ⟨x.1.val,(projExact qq x.1.val).mpr ⟨ht,rfl⟩,he.symm ▸ hmY⟩

#print axioms fixed_high_at_cut
#print axioms literal_factor_diagonalProjection
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

