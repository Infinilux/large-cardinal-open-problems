import Mitchell.Products

/-! # Disjoint cofinal blocks and private anchors for a countable order -/
namespace Mitchell
universe v

def AtMostCountable (P : Type v) := ∃ c : P → Nat, Function.Injective c

structure Strict {P : Type v} (r : P → P → Prop) : Prop where
  irrefl (s) : ¬ r s s
  trans {s t u} : r s t → r t u → r s u

theorem Strict.dual {P : Type v} {r : P → P → Prop} (h : Strict r) :
    Strict (fun x y => r y x) := ⟨h.irrefl, fun a b => h.trans b a⟩

namespace Slots
variable {P : Type v} (c : P → Nat) (r : P → P → Prop)

/-- Each diagonal of ℕ² is placed between consecutive squares. -/
def cell (m n : Nat) := (m+n)*(m+n) + m

theorem cell_lt {m n i k : Nat} (h : m+n < i+k) : cell m n < cell i k := by
  have e := Nat.mul_le_mul h h
  rw [Nat.succ_mul, Nat.mul_succ] at e
  unfold cell
  omega

theorem cell_inj {m n i k : Nat} (e : cell m n = cell i k) : m = i ∧ n = k := by
  rcases Nat.lt_trichotomy (m+n) (i+k) with h|h|h
  · exact False.elim ((Nat.ne_of_lt (cell_lt h)) e)
  · unfold cell at e
    rw [h] at e
    omega
  · exact False.elim ((Nat.ne_of_lt (cell_lt h)) e.symm)

theorem cell_high (m n : Nat) : n ≤ cell m n := by
  by_cases h : m+n = 0
  · omega
  · have e := Nat.mul_le_mul_left (m+n) (show 1 ≤ m+n by omega)
    rw [Nat.mul_one] at e
    unfold cell
    omega

def pin (s : P) := cell (c s) 0

def block (s : P) : Mask := fun i =>
  ∃ u, (s = u ∨ r s u) ∧ ∃ n, i = cell (c u) n

def slots (s : P) : Mask := fun i => block c r s i ∧ i ≠ pin c s

theorem pin_mem (s : P) : block c r s (pin c s) := ⟨s, .inl rfl, 0, rfl⟩

theorem pin_out (s : P) : ¬ slots c r s (pin c s) := fun h => h.2 rfl

theorem cofinal (s : P) (n : Nat) : ∃ i, n < i ∧ slots c r s i := by
  refine ⟨cell (c s) (n+1), cell_high _ _, ⟨s, .inl rfl, n+1, rfl⟩, fun he => ?_⟩
  exact Nat.succ_ne_zero _ (cell_inj he).2

variable {c r}

theorem contained (hc : Function.Injective c) (hr : Strict r) {s t : P} (h : r s t) :
    ∀ i, block c r t i → slots c r s i := by
  rintro i ⟨u, hu, n, rfl⟩
  have hsu : r s u := hu.elim (fun e => e ▸ h) (hr.trans h)
  refine ⟨⟨u, .inr hsu, n, rfl⟩, fun e => ?_⟩
  have eq : u = s := hc (cell_inj e).1
  exact hr.irrefl s (eq ▸ hsu)

theorem private_slots (hc : Function.Injective c) {s t : P} (hne : s ≠ t) (h : ¬ r s t)
    (n : Nat) : ∃ i, n < i ∧ slots c r t i ∧ ¬ slots c r s i := by
  refine ⟨cell (c t) (n+1), cell_high _ _, ⟨⟨t, .inl rfl, n+1, rfl⟩,
    fun he => Nat.succ_ne_zero _ (cell_inj he).2⟩, ?_⟩
  rintro ⟨⟨u, hu, k, he⟩, _⟩
  have eq : t = u := hc (cell_inj he).1
  subst u
  exact hu.elim hne h

theorem pin_inj (hc : Function.Injective c) : Function.Injective (pin c) :=
  fun _ _ h => hc (cell_inj h).1

end Slots
end Mitchell
