import KYPortableSameHeadAmenable

/-! The real high-tail comparison directly fits the exact eventual
equality premise of the named lift. Reindexing changes only the
condition representation, not which head or tail generic is used. -/

set_option Elab.async false
set_option maxHeartbeats 1950000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation KYGroundModel ZFSyntax
open scoped Classical
attribute [local instance] memOrder

universe u v w x y z
variable {P : Type u} {T : Type v} {P' : Type w} {T' : Type x}
variable [Preorder P] [Preorder T] [Preorder P'] [Preorder T']

theorem reindex_eventual_unpush {N : Type y} (B : Frame P N) (i : P ≃o P') (F : Set P) (a b : N) :
    eventualEq (reindexFrame B i.symm) (i '' F) a b ↔ eventualEq B F a b := by
  constructor
  · rintro ⟨q,⟨p,hp,rfl⟩,he⟩
    change B.eqF (i.symm (i p)) a b at he
    exact ⟨p,hp,by simpa only [i.symm_apply_apply] using he⟩
  · rintro ⟨p,hp,he⟩
    refine ⟨i p,⟨p,hp,rfl⟩,?_⟩
    change B.eqF (i.symm (i p)) a b
    rw [i.symm_apply_apply]
    exact he

theorem image_product_order (i : P ≃o P') (k : T ≃o T') (F : Set P) (H : Set T) :
    (i.prodCongr k) '' (F ×ˢ H) = (i '' F) ×ˢ (k '' H) := by
  ext q
  rcases q with ⟨q,t⟩
  constructor
  · rintro ⟨⟨p,s⟩,⟨hp,hs⟩,h⟩
    exact ⟨⟨p,hp,congrArg Prod.fst h⟩,⟨s,hs,congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨p,hp,hq⟩,⟨s,hs,ht⟩⟩
    exact ⟨(p,s),⟨hp,hs⟩,Prod.ext hq ht⟩

variable {A : Type y} {B : Type z} (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

/-- This has precisely the eventual-equality conclusion accepted by
named_lift_amenability, for the chosen source condition types, not
only for an unrelated literal subtype presentation. -/
theorem product_frame_eq_from_target_generic {HeadNames : Type*} {ProductNames : Type*}
    (PP QQ TT : A) (H L : B) (Z : Tags (A:=A))
    (fac : LiteralPresentation S (e QQ) (LiteralCond S (e PP) × LiteralCond S (e TT)))
    (literal : ∀ (p : LiteralCond S (e PP)) (t : LiteralCond S (e TT)), fac.code (p,t)=union S N p.val t.val)
    (projection : ∀ (q : LiteralCond S (e PP) × LiteralCond S (e TT)) p,
      S (pair S N (fac.code q) p) L ↔ S q.2.val H ∧ p=q.1.val)
    (generic : ∀ D : A, (∀ t, R t TT → ∃ s, R s TT ∧ le R s t ∧ R s D) →
      ∃ h, R h TT ∧ S (e h) H ∧ R h D)
    (dir : ∀ {h t}, h∈highTrace S (e TT) H → t∈highTrace S (e TT) H →
      ∃ s∈highTrace S (e TT) H, s≤h ∧ s≤t)
    (up : ∀ {h t}, h∈highTrace S (e TT) H → h≤t → t∈highTrace S (e TT) H)
    (headIso : P ≃o LiteralCond S (e PP)) (tailIso : T ≃o LiteralCond S (e TT))
    (headF : Set P) (tailH : Set T) (tailExact : tailIso '' tailH=highTrace S (e TT) H)
    (headFrame : Frame P HeadNames) (prodFrame : Frame (P × T) ProductNames)
    (headCode : HeadNames → B) (tgtCode : ProductNames → A) (slice : ProductNames → HeadNames)
    (sliceExact : ∀ a, Slice S N (e QQ) L (e (tgtCode a)) (headCode (slice a)))
    (targetAtomic : ∀ (q : P × T) a b, prodFrame.eqF q a b ↔ Atom R M QQ Z
      (targetCondition R S j QQ
        ⟨fac.code (headIso q.1,tailIso q.2),fac.typed S _⟩).val (tgtCode a) (tgtCode b) Z.eq)
    (headAtomic : ∀ p a b, headFrame.eqF p a b ↔ Atom S N (e PP) (endTags R S j Z)
      (headIso p).val (headCode a) (headCode b) (e Z.eq)) :
    ∀ a b, eventualEq prodFrame (headF ×ˢ tailH) a b ↔ eventualEq headFrame headF (slice a) (slice b) := by
  let ix := headIso.prodCongr tailIso
  let head := reindexFrame headFrame headIso.symm
  let prod := reindexFrame prodFrame ix.symm
  have hProd (q : LiteralCond S (e PP) × LiteralCond S (e TT)) (a b : ProductNames) :
      prod.eqF q a b ↔ Atom R M QQ Z
        (targetCondition R S j QQ ⟨fac.code q,fac.typed S q⟩).val (tgtCode a) (tgtCode b) Z.eq := by
    have h := targetAtomic (ix.symm q) a b
    have eq : (headIso (ix.symm q).1,tailIso (ix.symm q).2)=q := ix.apply_symm_apply q
    simpa only [prod,reindexFrame,eq] using h
  have hHead (p : LiteralCond S (e PP)) (a b : HeadNames) :
      head.eqF p a b ↔ Atom S N (e PP) (endTags R S j Z) p.val (headCode a) (headCode b) (e Z.eq) := by
    simpa only [head,reindexFrame,headIso.apply_symm_apply] using headAtomic (headIso.symm p) a b
  intro a b
  have t := same_head_eventual_of_target_generic R S M N j PP QQ TT H L Z fac literal projection generic
    dir up prod head tgtCode headCode slice sliceExact hProd hHead (headIso '' headF) a b
  have eProd : ix '' (headF ×ˢ tailH) = (headIso '' headF) ×ˢ highTrace S (e TT) H := by
    rw [← tailExact,← image_product_order]
  rw [← eProd] at t
  exact (reindex_eventual_unpush prodFrame ix _ a b).symm.trans
    (t.trans (reindex_eventual_unpush headFrame headIso _ _ _))

#print axioms product_frame_eq_from_target_generic

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

