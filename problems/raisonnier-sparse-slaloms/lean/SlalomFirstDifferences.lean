import RaisonnierBasics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
set_option autoImplicit false
namespace Raisonnier
open Set
open scoped Classical

noncomputable def branches {β : Type*} (W : Finset (ℕ → β)) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i => ∃ x ∈ W, ∃ y ∈ W, FirstAt x y i)

theorem mem_branches {β : Type*} {W : Finset (ℕ → β)} {i n : ℕ} :
    i ∈ branches W n ↔ i < n ∧ ∃ x ∈ W, ∃ y ∈ W, FirstAt x y i := by
  classical
  simp [branches]

noncomputable def prefixSet {β : Type*} (W : Finset (ℕ → β)) (n : ℕ) :
    Finset (Fin n → β) := by
  classical
  exact W.image (pref n)

theorem prefixSet_trunc {β : Type*} (W : Finset (ℕ → β)) (n : ℕ) :
    (prefixSet W (n+1)).image (fun p : Fin (n+1) → β => fun i : Fin n => p i.castSucc)
      = prefixSet W n := by
  classical
  ext p
  simp only [prefixSet, Finset.mem_image]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨pref (n+1) x,⟨x,hx,rfl⟩,rfl⟩

theorem prefixSet_card_le {β : Type*} (W : Finset (ℕ → β)) (n : ℕ) :
    (prefixSet W n).card ≤ (prefixSet W (n+1)).card := by
  classical
  rw [← prefixSet_trunc W n]
  exact Finset.card_image_le

theorem prefixSet_card_lt {β : Type*} {W : Finset (ℕ → β)} {n : ℕ}
    (h : ∃ x ∈ W, ∃ y ∈ W, FirstAt x y n) :
    (prefixSet W n).card < (prefixSet W (n+1)).card := by
  classical
  obtain ⟨x,hx,y,hy,hd⟩ := h
  let f (p : Fin (n+1) → β) (i : Fin n) : β := p i.castSucc
  have hEq : (prefixSet W (n+1)).image f = prefixSet W n := prefixSet_trunc W n
  have hnx : ¬ Set.InjOn f (↑(prefixSet W (n+1)) : Set (Fin (n+1) → β)) := by
    intro hInj
    have hx' : pref (n+1) x ∈ prefixSet W (n+1) :=
      Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have hy' : pref (n+1) y ∈ prefixSet W (n+1) :=
      Finset.mem_image.mpr ⟨y,hy,rfl⟩
    have heq : f (pref (n+1) x) = f (pref (n+1) y) :=
      funext fun i => hd.2 i i.isLt
    have hh := hInj hx' hy' heq
    exact hd.1 (congrFun hh ⟨n,Nat.lt_succ_self n⟩)
  have hle := prefixSet_card_le W n
  have hne : (prefixSet W n).card ≠ (prefixSet W (n+1)).card := by
    intro heq
    apply hnx
    apply Finset.card_image_iff.mp
    rw [hEq]
    exact heq
  omega

theorem branch_count {β : Type*} (W : Finset (ℕ → β)) (n : ℕ) :
    (branches W n).card ≤ W.card := by
  classical
  have h (n : ℕ) : (branches W n).card ≤ (prefixSet W n).card := by
    induction n with
    | zero => simp [branches]
    | succ n ih =>
      by_cases hb : ∃ x ∈ W, ∃ y ∈ W, FirstAt x y n
      · have hEq : branches W (n+1) = insert n (branches W n) := by
          ext i
          simp only [mem_branches, Finset.mem_insert]
          constructor
          · rintro ⟨hi,hh⟩
            by_cases e : i = n
            · exact Or.inl e
            · exact Or.inr ⟨by omega,hh⟩
          · rintro (rfl | ⟨hi,hh⟩)
            · exact ⟨by omega,hb⟩
            · exact ⟨by omega,hh⟩
        have hn : n ∉ branches W n := by simp [mem_branches]
        rw [hEq, Finset.card_insert_of_notMem hn]
        have := prefixSet_card_lt hb
        omega
      · have hEq : branches W (n+1) = branches W n := by
          ext i
          simp only [mem_branches]
          constructor
          · rintro ⟨hi,hh⟩
            have hne : i ≠ n := fun e => hb (e ▸ hh)
            exact ⟨by omega,hh⟩
          · rintro ⟨hi,hh⟩
            exact ⟨by omega,hh⟩
        rw [hEq]
        exact ih.trans (prefixSet_card_le W n)
  exact (h n).trans (by unfold prefixSet; exact Finset.card_image_le)

theorem exists_avoiding_block {β : Type*} (f : Partition) (s t : ℕ)
    (W : Finset (ℕ → β)) (h : W.card < t - s) :
    ∃ l, s ≤ l ∧ l < t ∧
      ∀ i ∈ Block f l, ∀ x ∈ W, ∀ y ∈ W, ¬ FirstAt x y i := by
  classical
  by_contra! hn
  have he (l : ℕ) (hl : l ∈ Finset.Ico s t) :
      ∃ i, i ∈ Block f l ∧ ∃ x ∈ W, ∃ y ∈ W, FirstAt x y i := by
    have hh := Finset.mem_Ico.mp hl
    exact hn l hh.1 hh.2
  choose i hi using he
  let g (l : {l // l ∈ Finset.Ico s t}) := i l.val l.property
  have hg : Function.Injective g := by
    intro a b hab
    by_contra! hne
    have hne' : a.val ≠ b.val := fun e => hne (Subtype.ext e)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact (block_lt hlt (hi a.val a.property).1 (hi b.val b.property).1).ne hab
    · exact (block_lt hlt (hi b.val b.property).1 (hi a.val a.property).1).ne hab.symm
  let G : {l // l ∈ Finset.Ico s t} ↪ {i // i ∈ branches W (f.d t)} :=
    ⟨fun l => ⟨g l,mem_branches.mpr ⟨
      (hi l.val l.property).1.2.trans_le (f.strict.monotone (by
        have := (Finset.mem_Ico.mp l.property).2; omega)),
      (hi l.val l.property).2⟩⟩,fun _ _ hh => hg (congrArg Subtype.val hh)⟩
  have hc := Fintype.card_le_of_embedding G
  simp only [Fintype.card_coe, Nat.card_Ico] at hc
  have := branch_count W (f.d t)
  omega

end Raisonnier

#print axioms Raisonnier.branch_count
#print axioms Raisonnier.exists_avoiding_block
