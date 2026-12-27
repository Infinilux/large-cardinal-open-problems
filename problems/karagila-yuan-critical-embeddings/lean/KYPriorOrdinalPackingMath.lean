import Mathlib.SetTheory.Ordinal.Arithmetic

set_option maxHeartbeats 350000
set_option Elab.async false

namespace KYGroundModel.PriorOrdinalPacking
open Ordinal Order
universe u

def Base (a : Ordinal.{u}) : Prop := a = 0 ∨ IsSuccLimit a

theorem split_finite (x : Ordinal.{u}) : ∃ a : Ordinal.{u}, ∃ n : ℕ, Base a ∧ x = a + (n : Ordinal.{u}) := by
  induction x using Ordinal.limitRecOn with
  | zero => exact ⟨0,0,.inl rfl,by simp⟩
  | add_one x ih =>
    obtain ⟨a,n,ha,hx⟩ := ih
    exact ⟨a,n+1,ha,by rw [hx,Nat.cast_succ,add_assoc]⟩
  | limit x hx _ => exact ⟨x,0,.inr hx,by simp⟩

theorem add_nat_lt_limit {a b : Ordinal.{u}} (hb : IsSuccLimit b) (ha : a<b)
    (n : ℕ) : a+(n : Ordinal.{u})<b := by
  induction n with
  | zero => simpa only [Nat.cast_zero,add_zero] using ha
  | succ n ih => simpa only [Nat.cast_succ,←add_assoc,succ_eq_add_one] using hb.succ_lt ih

theorem lower_of_lt_base {a b : Ordinal.{u}} (hb : Base b) (ha : a<b) (n : ℕ) :
    a+(n : Ordinal.{u})<b := by
  rcases hb with rfl|h
  · exact (not_lt_of_ge (show 0 ≤ a from zero_le) ha).elim
  · exact add_nat_lt_limit h ha n

theorem split_unique {a b : Ordinal.{u}} {m n : ℕ} (ha : Base a) (hb : Base b)
    (he : a+(m : Ordinal.{u}) = b+(n : Ordinal.{u})) : a=b ∧ m=n := by
  have h₁ : a≤a+(m : Ordinal.{u}) := le_add_right le_rfl
  have h₂ : b≤b+(n : Ordinal.{u}) := le_add_right le_rfl
  rcases lt_trichotomy a b with h|rfl|h
  · exact ((lower_of_lt_base hb h m).not_ge (he.symm ▸ h₂)).elim
  · have hmn : (m : Ordinal.{u}) = n := add_left_cancel he
    exact ⟨rfl,by exact_mod_cast hmn⟩
  · exact ((lower_of_lt_base ha h n).not_ge (he ▸ h₁)).elim

/-- Bit interleaving is injective on each ordinal's finite-tail
decomposition, even if its ordinal is externally countable. -/
theorem parity_injective {a b : Ordinal.{u}} {m n i j : ℕ}
    (ha : Base a) (hb : Base b) (hi : i<2) (hj : j<2)
    (he : a+((2*m+i : ℕ) : Ordinal.{u}) = b+((2*n+j : ℕ) : Ordinal.{u})) :
    (a+(m : Ordinal.{u}) = b+(n : Ordinal.{u})) ∧ i=j := by
  obtain ⟨rfl,hn⟩ := split_unique ha hb he
  have hmn : m=n := by omega
  exact ⟨by rw [hmn],by omega⟩

/-- All packed values for both bits lie below one finite extension of β,
no matter what β's ambient cardinality is. -/
theorem parity_below {a b : Ordinal.{u}} {m n i : ℕ}
    (hb : Base b) (hi : i<2)
    (h : a+(m : Ordinal.{u}) < b+(n : Ordinal.{u})) (ha : Base a) :
    a+((2*m+i : ℕ) : Ordinal.{u}) < b+((2*n+2 : ℕ) : Ordinal.{u}) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (lower_of_lt_base hb hab _).trans_le (le_add_right le_rfl)
  · rw [add_lt_add_iff_left] at h ⊢
    have hm : m < n := by exact_mod_cast h
    exact_mod_cast (show 2*m+i < 2*n+2 by omega)
  · have hh := lower_of_lt_base ha hba n
    exact ((le_add_right (show a≤a from le_rfl)).not_gt (h.trans hh)).elim

#print axioms parity_below
end KYGroundModel.PriorOrdinalPacking
