import BlockSupport
import Mathlib.Data.Nat.Find

/-! The empty-supported two-bounded complement coloring, at every arity
at least the half-block size. It is an actual involution on the finite
subsets, defined by the least qualifying block. -/
namespace RainbowBlocks
open scoped Classical
variable {r m : ℕ}

def qualifies (S : MSet (2*r) m) (i : ℕ) : Prop := (S.val ∩ block i).card=r
def flipFinset (i : ℕ) (S : Finset (Atom k)) : Finset (Atom k) :=
  (S \ block i) ∪ (block i \ S)

lemma flipFinset_slice (i : ℕ) (S : Finset (Atom k)) :
    flipFinset i S ∩ block i=block i \ S := by
  ext x
  by_cases h : x.1=i <;> simp [flipFinset,h]

lemma flipFinset_other {i j : ℕ} (h : i≠j) (S : Finset (Atom k)) :
    flipFinset i S ∩ block j=S∩block j := by
  ext x
  by_cases hxj : x.1=j
  · simp [flipFinset,hxj,h.symm]
  · simp [hxj]

lemma flipFinset_involutive (i : ℕ) (S : Finset (Atom k)) : flipFinset i (flipFinset i S)=S := by
  ext x
  by_cases h : x.1=i <;> simp [flipFinset,h]

lemma flipFinset_card (S : MSet (2*r) m) (i : ℕ) (h : qualifies S i) :
    (flipFinset i S.val).card=m := by
  unfold flipFinset
  have hd : Disjoint (S.val \ block i) (block i \ S.val) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [Finset.card_union_of_disjoint hd,Finset.card_sdiff,Finset.card_sdiff,S.property,card_block,
      Finset.inter_comm (block i) S.val]
  change (S.val ∩ block i).card=r at h
  rw [h]
  have hc := Finset.card_le_card (Finset.inter_subset_left : S.val∩block i⊆S.val)
  rw [h,S.property] at hc
  omega

def flipAt (S : MSet (2*r) m) (i : ℕ) (h : qualifies S i) : MSet (2*r) m :=
  ⟨flipFinset i S.val,flipFinset_card S i h⟩
lemma flipAt_qualifies (S : MSet (2*r) m) (i : ℕ) (h : qualifies S i) (j : ℕ) :
    qualifies (flipAt S i h) j ↔ qualifies S j := by
  by_cases e : i=j
  · subst j
    unfold qualifies
    rw [show (flipAt S i h).val=flipFinset i S.val by rfl,flipFinset_slice,Finset.card_sdiff,card_block]
    change (S.val∩block i).card=r at h
    rw [h]
    omega
  · unfold qualifies
    rw [show (flipAt S i h).val=flipFinset i S.val by rfl,flipFinset_other e]
lemma flipAt_involutive (S : MSet (2*r) m) (i : ℕ) (h : qualifies S i)
    (h' : qualifies (flipAt S i h) i) :
    flipAt (flipAt S i h) i h'=S := Subtype.ext (flipFinset_involutive i S.val)
lemma flipAt_ne (hr : 0<r) (S : MSet (2*r) m) (i : ℕ) (h : qualifies S i) :
    flipAt S i h≠S := by
  intro e
  have hh : (S.val∩block i).Nonempty := Finset.card_pos.mp (h.symm ▸ hr)
  obtain ⟨x,hx⟩ := hh
  have hxS := (Finset.mem_inter.mp hx).1
  have hxi := (Finset.mem_inter.mp hx).2
  have hn : x∉(flipAt S i h).val := by
    change x∉flipFinset i S.val
    simp [flipFinset,hxS,(mem_block x i).mp hxi]
  rw [e] at hn
  exact hn hxS

lemma move_block (g : BlockPerm k) (i : ℕ) : moveFinset g (block i)=block i := by
  apply moveFinset_eq_self
  intro x hx
  simpa only [mem_block,g.property] using hx

lemma move_qualifies (g : BlockPerm (2*r)) (S : MSet (2*r) m) (i : ℕ) :
    qualifies (move g S) i ↔ qualifies S i := by
  change (moveFinset g S.val ∩ block i).card=r ↔ _
  have e : moveFinset g S.val ∩ block i=moveFinset g (S.val∩block i) := by
    simp only [moveFinset,Finset.map_inter]
    change moveFinset g S.val ∩ block i=moveFinset g S.val ∩ moveFinset g (block i)
    rw [move_block]
  rw [e]
  simp [moveFinset,qualifies]

lemma move_flipAt (g : BlockPerm (2*r)) (S : MSet (2*r) m) (i : ℕ)
    (h : qualifies S i) (h' : qualifies (move g S) i) :
    move g (flipAt S i h)=flipAt (move g S) i h' := by
  apply Subtype.ext
  change moveFinset g (flipFinset i S.val)=flipFinset i (moveFinset g S.val)
  simp only [flipFinset,moveFinset,Finset.map_union,Finset.map_sdiff]
  change (moveFinset g S.val \ moveFinset g (block i)) ∪
    (moveFinset g (block i) \ moveFinset g S.val)=_
  rw [move_block]
  rfl

noncomputable def star (S : MSet (2*r) m) : MSet (2*r) m :=
  if h : ∃ i,qualifies S i then flipAt S (Nat.find h) (Nat.find_spec h) else S

theorem star_involutive : Function.Involutive (star (r:=r) (m:=m)) := by
  intro S
  by_cases h : ∃ i,qualifies S i
  · have hs : star S=flipAt S (Nat.find h) (Nat.find_spec h) := by simp [star,h]
    have hc (i : ℕ) : qualifies (star S) i ↔ qualifies S i := by
      rw [hs]
      exact flipAt_qualifies _ _ _ _
    have h' : ∃ i,qualifies (star S) i := ⟨Nat.find h,(hc _).mpr (Nat.find_spec h)⟩
    have ef : Nat.find h'=Nat.find h := Nat.find_congr' (hc _)
    have hs' : star (star S)=flipAt (star S) (Nat.find h') (Nat.find_spec h') := by rw [star,dite_eq_left h']
    apply Subtype.ext
    change (star (star S)).val=S.val
    rw [hs',show (flipAt (star S) (Nat.find h') (Nat.find_spec h')).val=flipFinset (Nat.find h') (star S).val by rfl,
      ef,hs]
    exact flipFinset_involutive _ _
  · have hs : star S=S := by simp [star,h]
    rw [hs,hs]

theorem star_commutes (g : BlockPerm (2*r)) (S : MSet (2*r) m) :
    move g (star S)=star (move g S) := by
  by_cases h : ∃ i,qualifies S i
  · have h' : ∃ i,qualifies (move g S) i := ⟨Nat.find h,(move_qualifies g S _).mpr (Nat.find_spec h)⟩
    have ef : Nat.find h'=Nat.find h := Nat.find_congr' (move_qualifies g S _)
    have hs : star S=flipAt S (Nat.find h) (Nat.find_spec h) := by simp [star,h]
    have hs' : star (move g S)=flipAt (move g S) (Nat.find h') (Nat.find_spec h') := by simp [star,h']
    rw [hs,hs']
    apply Subtype.ext
    change moveFinset g (flipFinset (Nat.find h) S.val) = flipFinset (Nat.find h') (moveFinset g S.val)
    rw [ef]
    exact congrArg Subtype.val (move_flipAt g S _ (Nat.find_spec h) ((move_qualifies g S _).mpr (Nat.find_spec h)))
  · have h' : ¬∃ i,qualifies (move g S) i := by
      rintro ⟨i,hi⟩
      exact h ⟨i,(move_qualifies g S i).mp hi⟩
    simp [star,h,h']

lemma move_injective (g : BlockPerm k) : Function.Injective (move (m:=m) g) := by
  intro S T h
  apply Subtype.ext
  ext x
  have e := congrArg Subtype.val h
  change moveFinset g S.val=moveFinset g T.val at e
  rw [←mem_moveFinset g S.val x,←mem_moveFinset g T.val x,e]

noncomputable def complementRel (r m : ℕ) : Setoid (MSet (2*r) m) where
  r S T := T=S ∨ T=star S
  iseqv :=
    ⟨fun S => Or.inl rfl,
      fun {S T} h => by
        rcases h with h|h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h,star_involutive]),
      fun {S T U} h h' => by
        rcases h with rfl|rfl <;> rcases h' with rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (star_involutive _)⟩

theorem complement_empty_supported : SupportedRel (complementRel r m) ∅ := by
  intro g _ S T
  change (move g T=move g S ∨ move g T=star (move g S)) ↔ (T=S ∨ T=star S)
  rw [←star_commutes,(move_injective g).eq_iff,(move_injective g).eq_iff]

theorem complement_two_bounded (r m : ℕ) : Bounded (complementRel r m) 2 := by
  classical
  intro S
  let f (T : {T : MSet (2*r) m // (complementRel r m).r S T}) : Bool := if T.val=S then false else true
  have hinj : Function.Injective f := by
    intro T U he
    apply Subtype.ext
    have ht : T.val=S ∨ T.val=star S := T.property
    have hu : U.val=S ∨ U.val=star S := U.property
    by_cases hT : T.val=S <;> by_cases hU : U.val=S
    · exact hT.trans hU.symm
    · simp [f,hT,hU] at he
    · simp [f,hT,hU] at he
    · exact (ht.resolve_left hT).trans (hu.resolve_left hU).symm
  have hfin := Finite.of_injective f hinj
  exact ⟨hfin,by simpa using Nat.card_le_card_of_injective f hinj⟩

#print axioms star_involutive
#print axioms star_commutes
#print axioms complement_empty_supported
#print axioms complement_two_bounded
end RainbowBlocks
