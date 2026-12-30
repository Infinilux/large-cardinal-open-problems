import Mitchell.Powers

/-!
# Sparse products on a common clock

Slot i has the manuscript's exponent i²+2i. Its forward exponent is this number
minus the number of chosen earlier slots. Empty slots act by identity.
Keeping the slots avoids enumeration and all finite/infinite case splits.
-/

namespace Mitchell
universe u
open Classical
abbrev Mask := Nat → Prop

def mark (i : Nat) := i*i + 2*i

theorem mark_step (i : Nat) : mark (i+1) = mark i + 2*i + 3 := by
  simp only [mark, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem mark_lb (i : Nat) : 3*i ≤ mark i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [mark_step]; omega

theorem mark_gap {i k : Nat} (h : i < k) : mark i + 3 ≤ mark k := by
  induction h with
  | refl => rw [mark_step]; omega
  | step _ ih => rw [mark_step]; omega

theorem mark_inj : Function.Injective mark := by
  intro i k h
  rcases Nat.lt_trichotomy i k with lt|eq|gt
  · have := mark_gap lt; omega
  · exact eq
  · have := mark_gap gt; omega

theorem mark_pred {i : Nat} (h : 0 < i) : mark i - 1 + 1 = mark i := by
  have := mark_lb i
  omega

noncomputable def count (S : Mask) : Nat → Nat
  | 0 => 0
  | n+1 => if S n then count S n + 1 else count S n

noncomputable def index (S : Mask) (i : Nat) := mark i - count S i

theorem count_le (S : Mask) (n) : count S n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [count]; split <;> omega

theorem index_eq (S : Mask) (i) : index S i + count S i = mark i := by
  unfold index
  have := count_le S i
  have := mark_lb i
  omega

theorem index_low (S : Mask) (i) : 2*i ≤ index S i := by
  have := index_eq S i
  have := count_le S i
  have := mark_lb i
  omega

theorem index_step (S : Mask) (i) : index S i + 2 ≤ index S (i+1) := by
  have he := index_eq S (i+1)
  rw [count, mark_step] at he
  have := index_eq S i
  split at he <;> omega

theorem index_gap (S : Mask) {i k : Nat} (h : i < k) : index S i + 2 ≤ index S k := by
  induction h with
  | refl => exact index_step S i
  | @step n _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ 2) (index_step S n))

variable {X : Type u} [Rank X] {j : X → X}

/-- Active slots A, using the forward exponents computed from S. -/
noncomputable def factors (j : X → X) (S A : Mask) (i : Nat) :=
  if A i then pow j (index S i) else id

noncomputable def prod (j : X → X) (S : Mask) := lim (factors j S S)
noncomputable def part (j : X → X) (S : Mask) := run (factors j S S)

namespace Start
variable (hj : Start j)
include hj

theorem schedule (S A : Mask) : Schedule (factors j S A) where
  good i := by
    unfold factors; split
    · exact hj.power _
    · exact Good.identity
  expands i := by
    unfold factors; split
    · exact hj.powerExp _
    · exact fun _ _ e => e
  fixed i := by
    intro x hx
    unfold factors; split
    · exact hj.powerFix _ x (grow (by have := index_low S i; omega) hx)
    · rfl

theorem partGood (S : Mask) (n) : Good (part j S n) :=
  (hj.schedule S S).prefixGood n

theorem prodGood (S : Mask) : Good (prod j S) :=
  (hj.schedule S S).approx.good

/-- At the next active slot, the finite prefix acts on the new exponent
by the exact count of earlier active slots. -/
theorem partApp (S : Mask) (n r : Nat) (h : ∀ k, k < n → mark k < r + count S n) :
    part j S n ⋆ pow j r = pow j (r + count S n) := by
  induction n generalizing r with
  | zero =>
    change id ⋆ pow j r = pow j r
    exact funext fun x => braid Map.identity (hj.power r).toElementary x
  | succ n ih =>
    change (part j S n ∘ factors j S S n) ⋆ pow j r = _
    have last := h n (Nat.lt_succ_self n)
    have earlier := fun k (hk : k < n) => h k (Nat.lt_succ_of_lt hk)
    rw [count] at last earlier ⊢
    by_cases hn : S n
    · rw [ite_eq_left hn] at last earlier ⊢
      have hr : index S n ≤ r := by
        have e := index_eq S n
        omega
      rw [factors, ite_eq_left hn, comp_app (hj.partGood S n).toMap
        (hj.power _).toMap (hj.power r).toElementary, hj.pow_app hr,
        ih (r+1) (by intro k hk; have := earlier k hk; omega), show r+1+count S n = r+(count S n+1) by omega]
    · rw [ite_eq_right hn] at earlier ⊢
      rw [factors, ite_eq_right hn]
      exact ih r earlier

theorem partLevel (S : Mask) (n r : Nat) (h : ∀ k, k < n → mark k < r + count S n) :
    part j S n L[r] = L[r + count S n] := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change part j S n (factors j S S n L[r]) = _
    have last := h n (Nat.lt_succ_self n)
    have earlier := fun k (hk : k < n) => h k (Nat.lt_succ_of_lt hk)
    rw [count] at last earlier ⊢
    by_cases hn : S n
    · rw [ite_eq_left hn] at last earlier ⊢
      have hr : index S n ≤ r := by
        have e := index_eq S n
        omega
      rw [factors, ite_eq_left hn, hj.powerShift hr, ih (r+1) (by intro k hk; have := earlier k hk; omega),
        show r+1+count S n = r+(count S n+1) by omega]
    · rw [ite_eq_right hn] at earlier ⊢
      rw [factors, ite_eq_right hn]
      exact ih r earlier

theorem insert (S : Mask) (n : Nat) (hn : S n) :
    part j S (n+1) = pow j (mark n) ∘ part j S n := by
  change part j S n ∘ factors j S S n = _
  have e := index_eq S n
  have he := hj.partApp S n (index S n) (by rw [e]; intro k hk; have := mark_gap hk; omega)
  rw [e] at he
  rw [factors, ite_eq_left hn, ← he]
  exact funext fun x => (braid (hj.partGood S n).toMap (hj.power _).toElementary x).symm

/-- If the later active factors all fix x, the limit is the prefix value. -/
theorem stop (S A : Mask) (n : Nat) (x : X)
    (hx : ∀ i, n ≤ i → A i → x ∈ᵣ L[index S i]) :
    lim (factors j S A) x = run (factors j S A) n x := by
  have e (k : Nat) (hk : n ≤ k) :
      run (factors j S A) k x = run (factors j S A) n x := by
    induction hk with
    | refl => rfl
    | @step i hi ih =>
      rw [run, Function.comp_apply, factors]
      split
      · rename_i hai
        rw [hj.powerFix _ _ (hx i hi hai)]
        exact ih
      · exact ih
  obtain ⟨m, hm⟩ := Rank.covers x
  rw [(hj.schedule S A).value (grow (Nat.le_max_left m n) hm)]
  exact e _ (Nat.le_max_right ..)

/-- Level immediately before a marked slot. -/
theorem before (S : Mask) (i : Nat) (hi0 : 0 < i) :
    prod j S L[index S i - 1] = L[mark i - 1] := by
  have hi := index_low S i
  have he := index_eq S i
  have h := hj.stop S S i L[index S i - 1] (by
    intro k hk _
    apply below
    rcases Nat.eq_or_lt_of_le hk with rfl|hlt
    · omega
    · have := index_gap S hlt; omega)
  exact h.trans ((hj.partLevel S i (index S i - 1) (by
    intro k hk; have := mark_gap hk; omega)).trans
    (level_eq.mpr (by omega)))

/-- The right boundary lands on the marked level or jumps over it. -/
theorem after (S : Mask) (i : Nat) :
    prod j S L[index S i] = L[if S i then mark i + 1 else mark i] := by
  have e := index_eq S i
  have h := hj.stop S S (i+1) L[index S i] (by
    intro k hk _
    apply below
    have := index_gap S (show i < k from hk)
    omega)
  have hp := hj.partLevel S i (index S i) (by rw [e]; intro k hk; have := mark_gap hk; omega)
  rw [e] at hp
  refine h.trans ?_
  change part j S (i+1) _ = _
  by_cases hi : S i
  · rw [ite_eq_left hi, hj.insert S i hi, Function.comp_apply, hp, hj.powerShift (Nat.le_refl _)]
  · change part j S i (factors j S S i _) = _
    rw [ite_eq_right hi, factors, ite_eq_right hi]
    exact hp

end Start
end Mitchell
