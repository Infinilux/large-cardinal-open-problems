import RecursiveSeparatorPruning
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PlanarScramble.Upper

variable {V E : Type*} {G : Graph V E}

/-- A 2/3-balanced split with at most c⌊√m⌋ separator vertices.
This is the graph-theoretic local premise; it is not asserted unconditionally. -/
structure BalancedSplit (G : Graph V E) (c : Nat) (A : List V) where
  sep : List V
  left : List V
  right : List V
  partition : (sep ++ left ++ right).Perm A
  left_balance : 3*left.length ≤ 2*A.length
  right_balance : 3*right.length ≤ 2*A.length
  no_cross : ∀ e : E, ¬ Between G left right e
  cost : sep.length ≤ c*A.length.sqrt

private theorem sqrt_balance {n m : Nat} (hn : 100 ≤ n) (hm : 3*m ≤ 2*n) :
    10*m.sqrt ≤ 9*n.sqrt := by
  let s := n.sqrt
  let t := m.sqrt
  have hs : 10 ≤ s := Nat.le_sqrt.mpr hn
  have hb : n < (s+1)^2 := by simpa [s, pow_two] using Nat.lt_succ_sqrt n
  have ht : t^2 ≤ m := Nat.sqrt_le' m
  have hpow := Nat.pow_le_pow_left (show 10*(s+1) ≤ 11*s by omega) 2
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have h₁ : 100*n < 121*s^2 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb (by decide)) hpow
  have h₂ : 3*t^2 ≤ 2*n := le_trans (Nat.mul_le_mul_left 3 ht) hm
  have h₃ : 3*(10*t)^2 < 3*(9*s)^2 := by
    simp only [Nat.mul_pow]
    omega
  by_contra! he
  have hge := Nat.pow_le_pow_left (show 9*s ≤ 10*t by omega) 2
  exact (not_le_of_gt h₃) (Nat.mul_le_mul_left 3 hge)

private def unit (c m : Nat) : Rat := (c : Rat)/(m.sqrt : Rat)
private def pool (c r : Nat) : Rat := 10*unit c r

def sqrtBudget (c r m : Nat) : Rat :=
  if m ≤ r then 0 else (m : Rat)*(pool c r-9*unit c m)

private theorem unit_nonneg (c m : Nat) : 0 ≤ unit c m := by
  unfold unit
  exact div_nonneg (by positivity) (by positivity)

private theorem unit_mono {c r m : Nat} (hr : 0 < r) (h : r ≤ m) :
    unit c m ≤ unit c r := by
  unfold unit
  apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.sqrt_pos.mpr hr)
  exact_mod_cast Nat.sqrt_le_sqrt h

private theorem unit_balance {c n m : Nat} (hn : 100 ≤ n) (hm : 3*m ≤ 2*n) (hp : 0 < m) :
    10*unit c n ≤ 9*unit c m := by
  unfold unit
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀]
  · have h := sqrt_balance hn hm
    have h' : (10 : Rat)*(m.sqrt : Rat) ≤ 9*(n.sqrt : Rat) := by exact_mod_cast h
    calc
      (10 : Rat)*(c : Rat)*(m.sqrt : Rat) = (c : Rat)*(10*(m.sqrt : Rat)) := by ring
      _ ≤ (c : Rat)*(9*(n.sqrt : Rat)) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = 9*(c : Rat)*(n.sqrt : Rat) := by ring
  · exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < n)
  · exact_mod_cast Nat.sqrt_pos.mpr hp

private theorem sqrt_child_bound {c r n m : Nat} (hr : 100 ≤ r) (hn : r < n)
    (hm : 3*m ≤ 2*n) :
    sqrtBudget c r m ≤ (m : Rat)*(pool c r-10*unit c n) := by
  have hz : 0 ≤ pool c r-10*unit c n := by
    have h := unit_mono (c := c) (by omega : 0 < r) (by omega : r ≤ n)
    unfold pool
    linarith only [h]
  unfold sqrtBudget
  split
  · exact mul_nonneg (by positivity) hz
  · have h := unit_balance (c := c) (by omega : 100 ≤ n) hm (by omega : 0 < m)
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)

private theorem sqrt_cost_bound {s c n : Nat} (hn : 0 < n) (hcost : s ≤ c*n.sqrt) :
    (s : Rat) ≤ (n : Rat)*unit c n := by
  unfold unit
  rw [← mul_div_assoc, le_div_iff₀]
  · exact_mod_cast (calc
      s*n.sqrt ≤ (c*n.sqrt)*n.sqrt := Nat.mul_le_mul_right _ hcost
      _ = c*(n.sqrt^2) := by rw [Nat.mul_assoc, pow_two]
      _ ≤ n*c := by
        rw [Nat.mul_comm n c]
        exact Nat.mul_le_mul_left _ (Nat.sqrt_le' n))
  · exact_mod_cast Nat.sqrt_pos.mpr hn

def to_budgeted_split {A : List V} {r c : Nat} (S : BalancedSplit G c A)
    (hr : 100 ≤ r) (hn : r < A.length) : BudgetedSplit G (sqrtBudget c r) A where
  sep := S.sep
  left := S.left
  right := S.right
  partition := S.partition
  left_smaller := by have := S.left_balance; omega
  right_smaller := by have := S.right_balance; omega
  no_cross := S.no_cross
  charge := by
    have hl := sqrt_child_bound (c := c) hr hn S.left_balance
    have hR := sqrt_child_bound (c := c) hr hn S.right_balance
    have hsum0 := S.partition.length_eq
    simp only [List.length_append] at hsum0
    have hsum : S.left.length + S.right.length ≤ A.length := by omega
    have hsum' : (S.left.length : Rat) + (S.right.length : Rat) ≤ (A.length : Rat) := by exact_mod_cast hsum
    have hmono := unit_mono (c := c) (by omega : 0 < r) (by omega : r ≤ A.length)
    let d := pool c r - 10*unit c A.length
    have hd : 0 ≤ d := by
      change 0 ≤ 10*unit c r - 10*unit c A.length
      linarith only [hmono]
    have hcost := sqrt_cost_bound (by omega : 0 < A.length) S.cost
    have hsumd := mul_le_mul_of_nonneg_right hsum' hd
    have hrw : sqrtBudget c r A.length = (A.length : Rat)*(pool c r-9*unit c A.length) := by
      simp only [sqrtBudget, ite_eq_right (Nat.not_le.mpr hn)]
    calc
      (S.sep.length : Rat) + sqrtBudget c r S.left.length + sqrtBudget c r S.right.length
          ≤ (A.length : Rat)*unit c A.length + (S.left.length : Rat)*d + (S.right.length : Rat)*d :=
            add_le_add (add_le_add hcost hl) hR
      _ = (A.length : Rat)*unit c A.length + ((S.left.length : Rat)+(S.right.length : Rat))*d := by ring
      _ ≤ (A.length : Rat)*unit c A.length + (A.length : Rat)*d := add_le_add_right hsumd _
      _ = (A.length : Rat)*(pool c r-9*unit c A.length) := by
        have q (a b d : Rat) : a*b+a*(d-10*b) = a*(d-9*b) := by ring
        exact q _ _ _
      _ = sqrtBudget c r A.length := hrw.symm

/-- Conditional multiway pruning from the one-step balanced split premise:
|S| ≤ 10 c N / ⌊√r⌋, with all remaining components of size at most r. -/
theorem recursive_square_root_separator (G : Graph V E) (r c : Nat)
    (hr : 100 ≤ r)
    (hlocal : ∀ A : List V, A.Nodup → r < A.length → Nonempty (BalancedSplit G c A)) :
    ∃ S : List V, S.Nodup ∧
      (S.length : Rat) ≤ 10*(c : Rat)*(G.vertices.length : Rat)/(r.sqrt : Rat) ∧
      SmallComponents G S r := by
  obtain ⟨S,hS,hcost,hcomp⟩ := recursive_small_components G r (sqrtBudget c r)
    (fun m hm => by rw [sqrtBudget, ite_eq_left hm])
    (fun A hA h => ⟨to_budgeted_split (hlocal A hA h).some hr h⟩)
  refine ⟨S,hS,le_trans hcost ?_,hcomp⟩
  have hpool : (G.vertices.length : Rat)*pool c r =
      10*(c : Rat)*(G.vertices.length : Rat)/(r.sqrt : Rat) := by
    simp only [pool, unit, div_eq_mul_inv]
    ring
  rw [← hpool]
  unfold sqrtBudget
  split
  · exact mul_nonneg (by positivity) (mul_nonneg (by decide) (unit_nonneg c r))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := unit_nonneg c G.vertices.length
    linarith only [h]

/-- Instantiating r=t² and N≤t³ gives the conditional upper exponent exactly,
using only natural powers and integer square roots. -/
theorem scramble_upper_cube_scale (G : Graph V E) (T : Scramble G) (t c : Nat)
    (ht : 10 ≤ t) (hn : G.vertices.length ≤ t^3)
    (hlocal : ∀ A : List V, A.Nodup → t^2 < A.length → Nonempty (BalancedSplit G c A))
    (hbip : BipartiteSparsity G) :
    OrderAtMost T (2*(10*c+1)*t^2) := by
  have ht' : 100 ≤ t^2 := Nat.pow_le_pow_left ht 2
  obtain ⟨S,hS,hcost,hcomp⟩ := recursive_square_root_separator G (t^2) c ht' hlocal
  have hroot : (t^2).sqrt = t := (Nat.eq_sqrt'.mpr ⟨le_rfl, Nat.pow_lt_pow_left (by omega) (by decide)⟩).symm
  rw [hroot, le_div_iff₀ (by exact_mod_cast (by omega : 0 < t))] at hcost
  have hsNat : S.length * t ≤ 10*c*G.vertices.length := by exact_mod_cast hcost
  have hM : S.length ≤ (10*c)*t^2 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t)
    calc
      S.length*t ≤ 10*c*G.vertices.length := hsNat
      _ ≤ 10*c*(t^3) := Nat.mul_le_mul_left _ hn
      _ = (10*c*t^2)*t := by simp only [pow_succ]; ac_rfl
  exact uniform_separator_order_bound G T (t^2) (10*c) hbip ⟨S,hS,hM,hcomp⟩

#print axioms recursive_square_root_separator
#print axioms scramble_upper_cube_scale

end PlanarScramble.Upper
