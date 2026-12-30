import SparseSlaloms
import Mathlib.Order.Filter.Cofinite
set_option autoImplicit false
namespace Raisonnier
open Set Filter

/-- The actual (possibly improper) filter of Definition 2.11. -/
def raisFilter (X : Set Cantor) : Filter ℕ where
  sets := {a | RMember X a}
  univ_sets := ⟨fun _ => 0, by simp⟩
  sets_of_superset := by
    rintro a b ⟨c,hc⟩ h
    exact ⟨c,fun x hx y hy hxy i hi => h (hc x hx y hy hxy i hi)⟩
  inter_sets := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact member_of_countableColor (fun x => (c x,d x)) fun x hx y hy hxy i hi =>
      ⟨hc x hx y hy (congrArg Prod.fst hxy) i hi,
       hd x hx y hy (congrArg Prod.snd hxy) i hi⟩

theorem raisFilter_iff_cover (X : Set Cantor) (a : Set ℕ) :
    a ∈ raisFilter X ↔ ∃ Y : ℕ → Set Cantor, X ⊆ ⋃ j, Y j ∧
      ∀ j, ∀ x ∈ Y j, ∀ y ∈ Y j, ∀ i, FirstAt x y i → i ∈ a :=
  member_iff_cover X a

theorem raisFilter_le_cofinite (X : Set Cantor) : raisFilter X ≤ cofinite := by
  apply le_cofinite_iff_compl_singleton_mem.mpr
  intro i
  change RMember X {i}ᶜ
  exact member_of_countableColor (fun x => x i) fun x _ y _ hxy j hj =>
    fun hh => hj.1 (by simpa [Set.mem_singleton_iff.mp hh] using hxy)

theorem raisFilter_bot_iff (X : Set Cantor) : raisFilter X = ⊥ ↔ X.Countable := by
  rw [← empty_mem_iff_bot, ← trivial_iff_countable]
  rfl

/-- Unboundedness exactly in the sense of Definition 2.3 and Note 2.1. -/
def FilterUnbounded (F : Filter ℕ) : Prop :=
  F = ⊥ ∨ ∀ g : ℕ → ℕ, ∃ e : ℕ → ℕ, StrictMono e ∧
    range e ∈ F ∧ ¬ (∃ N, ∀ n ≥ N, e n ≤ g n)

theorem rUnbounded_iff_actual (X : Set Cantor) :
    RUnbounded X ↔ FilterUnbounded (raisFilter X) := by
  unfold RUnbounded FilterUnbounded
  rw [← empty_mem_iff_bot]
  rfl

theorem question81a_actual (X : Set Cantor) (b : ℕ → ℕ) (hb : ∀ M, ∃ n, M ≤ b n) :
    FilterUnbounded (raisFilter X) ↔ SparseCapture X b :=
  (rUnbounded_iff_actual X).symm.trans (question81a X b hb)

theorem question81a_actual_linear (X : Set Cantor) :
    FilterUnbounded (raisFilter X) ↔ SparseCapture X (fun n => n+1) :=
  (rUnbounded_iff_actual X).symm.trans (question81a_linear X)

end Raisonnier

#print axioms Raisonnier.question81a_actual
#print axioms Raisonnier.question81a_actual_linear
