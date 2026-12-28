import PartitionInvolutions

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal
universe u
variable {α : Type u}

def Fixed (s : Perm α) : Set α := {x | s x=x}
def Moved (s : Perm α) : Set α := {x | s x≠x}
noncomputable def Rep (s : Perm α) : Set α :=
  {x | embeddingToCardinal x < embeddingToCardinal (s x)}

theorem rep_moved {s : Perm α} {x : α} (h : x∈Rep s) : x∈Moved s := by
  intro he
  change embeddingToCardinal x < embeddingToCardinal (s x) at h
  rw [he] at h
  exact (lt_irrefl _) h

theorem rep_flip {s : Perm α} (hs : Involutive s) {x : α} (hx : x∈Moved s) :
    x∈Rep s ∨ s x∈Rep s := by
  rcases lt_or_gt_of_ne (fun h => hx (embeddingToCardinal.injective h.symm)) with h|h
  · exact Or.inl h
  · right
    change embeddingToCardinal (s x) < embeddingToCardinal (s (s x))
    rwa [hs]

theorem rep_flip_disjoint {s : Perm α} (hs : Involutive s) {x : α} (hx : x∈Rep s) : s x∉Rep s := by
  intro h
  change embeddingToCardinal (s x) < embeddingToCardinal (s (s x)) at h
  rw [hs] at h
  exact lt_asymm hx h

noncomputable def repPoint (s : Perm α) (x : α) : α := if x∈Rep s then x else s x

theorem repPoint_mem {s : Perm α} (hs : Involutive s) {x : α} (hx : x∈Moved s) : repPoint s x∈Rep s := by
  rcases rep_flip hs hx with hr|hr
  · simp [repPoint,hr]
  · by_cases h : x∈Rep s <;> simp [repPoint,h,hr]

theorem repPoint_invariant {s : Perm α} (hs : Involutive s) (x : α) : repPoint s (s x)=repPoint s x := by
  unfold repPoint
  by_cases h : x∈Rep s
  · simp [h,rep_flip_disjoint hs h]
    exact hs x
  · by_cases hm : x∈Moved s
    · have hh := (rep_flip hs hm).resolve_left h
      simp [h,hh]
    · have he : s x=x := by simpa [Moved] using hm
      simp [he]

/-- Choose one representative of each two-cycle by the ambient well order.
This is an actual bijection, not a cardinal-count assumption. -/
noncomputable def movedEncode (s : Perm α) (hs : Involutive s) : (Rep s × Bool) ≃ Moved s := by
  let f : Rep s × Bool → Moved s := fun x => if x.2 then
    ⟨s x.1,fun h => rep_moved x.1.property ((hs x.1.val).symm.trans h).symm⟩ else ⟨x.1,rep_moved x.1.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨x,b⟩ ⟨y,c⟩ h
    have h' := congrArg Subtype.val h
    cases b <;> cases c <;> simp [f] at h' ⊢
    · exact Subtype.ext h'
    · exact (rep_flip_disjoint hs y.property (h' ▸ x.property)).elim
    · exact (rep_flip_disjoint hs x.property (h'.symm ▸ y.property)).elim
    · exact Subtype.ext h'
  · intro x
    rcases rep_flip hs x.property with hr|hr
    · refine ⟨(⟨x,hr⟩,false),?_⟩
      apply Subtype.ext
      simp [f]
    · refine ⟨(⟨s x,hr⟩,true),?_⟩
      apply Subtype.ext
      simp [f]
      exact hs x

@[simp] theorem movedEncode_false (s : Perm α) (hs : Involutive s) (x : Rep s) :
    ((movedEncode s hs (x,false)).val : α)=x := rfl
@[simp] theorem movedEncode_true (s : Perm α) (hs : Involutive s) (x : Rep s) :
    ((movedEncode s hs (x,true)).val : α)=s x := rfl

theorem fixed_moved_disjoint (s : Perm α) : Moved s=(Fixed s)ᶜ := rfl

noncomputable def splitEncode (s : Perm α) (hs : Involutive s) : (Fixed s ⊕ (Rep s × Bool)) ≃ α :=
  (Equiv.sumCongr (Equiv.refl _) ((movedEncode s hs).trans (Set.equivOfEq (fixed_moved_disjoint s)))).trans (Equiv.Set.sumCompl _)

@[simp] theorem splitEncode_fixed (s : Perm α) (hs : Involutive s) (x : Fixed s) :
    splitEncode s hs (Sum.inl x)=x := rfl
@[simp] theorem splitEncode_false (s : Perm α) (hs : Involutive s) (x : Rep s) :
    splitEncode s hs (Sum.inr (x,false))=x := rfl
@[simp] theorem splitEncode_true (s : Perm α) (hs : Involutive s) (x : Rep s) :
    splitEncode s hs (Sum.inr (x,true))=s x := rfl

theorem card_fixed_rep (s : Perm α) (hs : Involutive s) : #α = #(Fixed s)+ #(Rep s)*2 := by
  have hh := Cardinal.mk_congr (splitEncode s hs).symm
  simpa [Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.mk_fintype] using hh

theorem card_moved_rep (s : Perm α) (hs : Involutive s) : #(Moved s) = #(Rep s)*2 := by
  have hh := Cardinal.mk_congr (movedEncode s hs).symm
  simpa [Cardinal.mk_prod,Cardinal.mk_fintype] using hh

def Balanced (s : Perm α) : Prop := Involutive s ∧ #(Fixed s)=#α ∧ #(Rep s)=#α

theorem balanced_from_full_moved (s : Perm α) (hs : Involutive s) (hinf : ℵ₀≤#α)
    (hf : #α≤ #(Fixed s)) (hm : #α≤ #(Moved s)) : Balanced s := by
  refine ⟨hs,hf.antisymm' (mk_subtype_le _),?_⟩
  apply le_antisymm (mk_subtype_le _)
  by_contra! h
  rw [card_moved_rep s hs] at hm
  exact (Cardinal.mul_lt_of_lt hinf h (lt_of_lt_of_le (by simp) hinf)).not_ge hm

theorem balanced_conjugate {s t : Perm α} (hs : Balanced s) (ht : Balanced t) :
    ∃ u : Perm α, s=u*t*u⁻¹ := by
  let ef := (Cardinal.eq.mp (ht.2.1.trans hs.2.1.symm)).some
  let er := (Cardinal.eq.mp (ht.2.2.trans hs.2.2.symm)).some
  let u := (splitEncode t ht.1).symm.trans ((Equiv.sumCongr ef (Equiv.prodCongr er (Equiv.refl Bool))).trans (splitEncode s hs.1))
  have utag (y : Fixed t ⊕ (Rep t × Bool)) :
      u (splitEncode t ht.1 y) = splitEncode s hs.1 ((Equiv.sumCongr ef (Equiv.prodCongr er (Equiv.refl Bool))) y) := by
    simp [u]
  have hu : ∀ x, s (u x)=u (t x) := by
    intro x
    obtain ⟨y,rfl⟩ := (splitEncode t ht.1).surjective x
    cases y with
    | inl a =>
      have hfix : t (splitEncode t ht.1 (.inl a))=splitEncode t ht.1 (.inl a) := by
        simp only [splitEncode_fixed]
        exact a.property
      rw [hfix,utag]
      exact (ef a).property
    | inr ab =>
      obtain ⟨a,b⟩ := ab
      cases b
      · have hflip : t (splitEncode t ht.1 (.inr (a,false))) = splitEncode t ht.1 (.inr (a,true)) := by simp
        rw [hflip,utag,utag]
        rfl
      · have hflip : t (splitEncode t ht.1 (.inr (a,true))) = splitEncode t ht.1 (.inr (a,false)) := by
          simp only [splitEncode_true,splitEncode_false]
          exact ht.1 a
        rw [hflip,utag,utag]
        exact hs.1 (er a)
  refine ⟨u,?_⟩
  ext x
  have := hu (u.symm x)
  simpa [Perm.mul_apply] using this

end Venkataramani
