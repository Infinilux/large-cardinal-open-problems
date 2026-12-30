import FreezeEvent

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open FFL.Entailment Bootstrapping Bootstrapping.Arithmetic

/-- The arithmetic binary representation of an arbitrary predicate restricted
to the first d standard naturals. This is a metatheoretic finite choice;
the predicate on all of ℕ need not be decidable by a machine. -/
theorem finite_mask (A : ℕ → Prop) (d : ℕ) :
    ∃ u : ℕ, u < Exp.exp d ∧ ∀ k : ℕ, k ∈ u ↔ k < d ∧ A k := by
  classical
  induction d with
  | zero =>
    exact ⟨0, by simp, fun k => by simp⟩
  | succ d ih =>
    obtain ⟨u,hlt,h⟩ := ih
    by_cases hd : A d
    · refine ⟨insert d u, (lt_exp_iff).2 ?_, ?_⟩
      · intro j hj
        rcases mem_bitInsert_iff.mp hj with rfl | hju
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt ((h j).1 hju).1
      · intro k
        rw [mem_bitInsert_iff,h k]
        constructor
        · rintro (rfl | ⟨hlt',hk⟩)
          · exact ⟨Nat.lt_succ_self _,hd⟩
          · exact ⟨Nat.lt_succ_of_lt hlt',hk⟩
        · rintro ⟨hlt',hk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with hl | he
          · exact Or.inr ⟨hl,hk⟩
          · exact Or.inl he
    · refine ⟨u,lt_trans hlt (exp_monotone.mpr (Nat.lt_succ_self d)), ?_⟩
      intro k
      rw [h k]
      constructor
      · rintro ⟨hk,ha⟩; exact ⟨Nat.lt_succ_of_lt hk,ha⟩
      · rintro ⟨hk,ha⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl | he
        · exact ⟨hl,ha⟩
        · exact (hd (he ▸ ha)).elim

/-- For any nonedge of the given c.e. preorder, at every sufficiently
large standard search stage its observed finite edge relation admits
a downward-closed binary mask separating the two indices. -/
theorem finite_color (E : EdgeMatrix) (P : ℕ → ℕ → Prop)
    (hr : ∀ i, P i i) (ht : ∀ i j k, P i j → P j k → P i k)
    (he : ∀ i j, P i j ↔ ∃ w, ℕ ⊧/![w,i,j] E.val)
    {i j d : ℕ} (_hi : i < d) (hj : j < d) (hn : ¬P i j) :
    ∃ u : ℕ, u < Exp.exp d ∧ Down E d u ∧ j ∈ u ∧ i ∉ u := by
  obtain ⟨u,hub,hu⟩ := finite_mask (fun k => ¬P i k) d
  refine ⟨u,hub,?_,(hu j).2 ⟨hj,hn⟩,fun h => (hu i).1 h |>.2 (hr i)⟩
  intro x hx y hy w hw hxy hyu
  exact (hu x).2 ⟨hx,fun hix => ((hu y).1 hyu).2 (ht i x y hix ((he x y).2 ⟨w,hxy⟩))⟩

#print axioms finite_mask
#print axioms finite_color
end FFL.FirstOrder.Arithmetic.HamkinsStonestrom
