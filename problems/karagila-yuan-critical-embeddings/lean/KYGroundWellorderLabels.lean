import KYGroundBucketEnumeration
import KYSetRecursion

/-! The ZFC ground supplies true ground-coded well-orders, rather than
an ambient well-order on the type of name representatives. -/
namespace KYGroundModel.GroundBucketEnumeration
open GroundDischarge GroundHS
open KYGroundModel.SetRecursion (Carrier Rel exists_ground_mostowski)
universe u
variable {P : Type u}

/-- Ground-coded wellorders of every actual ground set, in an absolute
external presentation. -/
def GroundWellOrders (C : CodedGround P) : Prop :=
  ∀ B : GroundType C, ∃ R : GroundType C, WellFounded (Rel C B R) ∧
    ∀ a b : Carrier C B, Rel C B R a b ∨ a = b ∨ Rel C B R b a

theorem ordinalLabellings_of_groundWellOrders (C : CodedGround P)
    (M : GroundModelZF C) (wo : GroundWellOrders C) : GroundOrdinalLabellings C := by
  intro B
  obtain ⟨R,wf,tri⟩ := wo B
  have hx (a b : Carrier C B) (h : ∀ p : Carrier C B, Rel C B R p a ↔ Rel C B R p b) : a = b := by
    rcases tri a b with hab | heq | hba
    · exact False.elim (wf.irrefl.irrefl a ((h a).2 hab))
    · exact heq
    · exact False.elim (wf.irrefl.irrefl b ((h b).1 hba))
  obtain ⟨T,S,e,ht,hm,hs⟩ := exists_ground_mostowski C M wf hx
  have hto : T.val.IsOrdinal := by
    apply ZFSet.isOrdinal_iff_trichotomous.2
    refine ⟨ht,Std.trichotomous_of_rel_or_eq_or_rel_swap ?_⟩
    intro a b
    obtain ⟨a',rfl⟩ := e.surjective a
    obtain ⟨b',rfl⟩ := e.surjective b
    rcases tri a' b' with hab | rfl | hba
    · exact Or.inl ((hm a' b').2 hab)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((hm b' a').2 hba))
  refine ⟨⟨T,hto,S,?_,?_,?_,?_⟩⟩
  · intro b hb
    let b' : Carrier C B := ⟨b,hb⟩
    have ha := (e b').property
    exact ⟨⟨(e b').val,C.transitive ha T.property⟩,ha,(hs _).2 ⟨b',rfl⟩⟩
  · intro b a a' hba hba'
    obtain ⟨c,hc⟩ := (hs _).1 hba
    obtain ⟨c',hc'⟩ := (hs _).1 hba'
    obtain ⟨hc0,hc1⟩ := ZFSet.pair_inj.1 hc
    obtain ⟨hc0',hc1'⟩ := ZFSet.pair_inj.1 hc'
    have he : c = c' := Subtype.ext (Subtype.ext (hc0.symm.trans hc0'))
    subst c'
    exact Subtype.ext (hc1.trans hc1'.symm)
  · intro b b' a hba hb'a
    obtain ⟨c,hc⟩ := (hs _).1 hba
    obtain ⟨c',hc'⟩ := (hs _).1 hb'a
    obtain ⟨hc0,hc1⟩ := ZFSet.pair_inj.1 hc
    obtain ⟨hc0',hc1'⟩ := ZFSet.pair_inj.1 hc'
    have he : c = c' := e.injective (Subtype.ext (hc1.symm.trans hc1'))
    subst c'
    exact Subtype.ext (hc0.trans hc0'.symm)
  · intro b a h
    obtain ⟨c,hc⟩ := (hs _).1 h
    exact ((ZFSet.pair_inj.1 hc).2).symm ▸ (e c).property

#print axioms ordinalLabellings_of_groundWellOrders
end KYGroundModel.GroundBucketEnumeration
