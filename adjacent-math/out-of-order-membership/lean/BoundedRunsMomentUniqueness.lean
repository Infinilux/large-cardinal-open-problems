/-
Formalization of §1 of `BoundedRunsMomentSketch.md`
(adjacent-math/out-of-order-membership): a word with few runs is uniquely
determined by finitely many positional moments.

Scope: only the moment-uniqueness lemma of §1. The logarithmic-space
algorithm (§2) and the matching lower bounds (§3) are NOT formalized.

Encoding notes (equivalent to the paper, positions shifted to 0-based):
positions are `0, …, n-1`, moments are `M_{c,d} = α_{i<n, v i = c} i^d`
for `d ≤ R`. The hypothesis "at most R+1 nonempty runs" is encoded per
letter `c` as: the indicator `1_{v i = c}` switches value at a set `S` of
at most `R` positions `j` (switch between `j` and `j+1`). The sign
polynomial is `±∏_{j ∈ S} (t - (j + 1/2))` as in the paper.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open Finset Polynomial

namespace BoundedRunsMoment

variable {α : Type*} [DecidableEq α]

/-- Indicator of letter `c` at position `i`, as a real number. -/
def ind (v : ℕ → α) (c : α) (i : ℕ) : ℝ := if v i = c then 1 else 0

/-- Positional moment `M_{c,d}` over positions `0, …, n-1`. -/
def moment (v : ℕ → α) (c : α) (n d : ℕ) : ℝ :=
  ∑ i ∈ range n, ind v c i * (i : ℝ) ^ d

/-- The indicator of `c` in `v` switches at most `R` times within `n`
positions: there is a switch set `S` of cardinality `≤ R` consisting
exactly of the positions `j` where `1_{v · = c}` changes between `j`
and `j+1`. This is the per-letter form of "at most `R+1` runs". -/
def BoundedSwitches (v : ℕ → α) (c : α) (n R : ℕ) : Prop :=
  ∃ S : Finset ℕ,
    (∀ j ∈ S, j + 1 < n) ∧
    (∀ j, j + 1 < n → (j ∈ S ↔ ¬ (v j = c ↔ v (j + 1) = c))) ∧
    S.card ≤ R

/-- Parity of the number of switches before `i` determines the indicator. -/
theorem indicator_iff_even_switches {v : ℕ → α} {c : α} {n : ℕ}
    {S : Finset ℕ}
    (hS : ∀ j, j + 1 < n → (j ∈ S ↔ ¬ (v j = c ↔ v (j + 1) = c)))
    {i : ℕ} (hi : i < n) :
    (v i = c) ↔ ((v 0 = c) ↔ Even (S.filter (· < i)).card) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < n := by omega
    have ih := ih hi'
    have hcard : (S.filter (· < i + 1)).card
        = (S.filter (· < i)).card + (if i ∈ S then 1 else 0) := by
      by_cases hiS : i ∈ S
      · have hset : S.filter (· < i + 1) = insert i (S.filter (· < i)) := by
          ext j
          by_cases hj : j = i
          · simp [hj, hiS]
          · simp only [mem_filter, mem_insert, hj, false_or]
            constructor
            · rintro ⟨hjS, hjlt⟩; exact ⟨hjS, by omega⟩
            · rintro ⟨hjS, hjlt⟩; exact ⟨hjS, by omega⟩
        rw [hset, if_pos hiS]
        have hnot : i ∉ S.filter (· < i) := by simp
        rw [card_insert_of_notMem hnot]
      · have hset : S.filter (· < i + 1) = S.filter (· < i) := by
          ext j
          by_cases hj : j = i
          · simp [hj, hiS]
          · simp only [mem_filter]
            constructor
            · rintro ⟨hjS, hjlt⟩; exact ⟨hjS, by omega⟩
            · rintro ⟨hjS, hjlt⟩; exact ⟨hjS, by omega⟩
        rw [hset, if_neg hiS, add_zero]
    have hflip : i ∈ S ↔ ¬ (v i = c ↔ v (i + 1) = c) := hS i hi
    rw [hcard]
    by_cases hiS : i ∈ S <;> by_cases hvi : v i = c <;>
      by_cases hv0 : v 0 = c <;> by_cases hev : Even (S.filter (· < i)).card <;>
      simp [hiS, hvi, hv0, hev, Nat.even_add_one] at ih hflip ⊢ <;> tauto

/-- The sign polynomial `±∏_{j ∈ S} (t - (j + 1/2))`, with the sign chosen
so that it is positive exactly where `v i = c`. -/
noncomputable def signPoly (v : ℕ → α) (c : α) (S : Finset ℕ) : ℝ[X] :=
  C ((if v 0 = c then 1 else -1) * (-1) ^ S.card) *
    ∏ j ∈ S, (X - C ((j : ℝ) + 1 / 2))

theorem natDegree_signPoly_le (v : ℕ → α) (c : α) (S : Finset ℕ) :
    (signPoly v c S).natDegree ≤ S.card := by
  have h1 : (signPoly v c S).natDegree
      ≤ (∏ j ∈ S, (X - C ((j : ℝ) + 1 / 2)) : ℝ[X]).natDegree :=
    natDegree_C_mul_le _ _
  have h2 : (∏ j ∈ S, (X - C ((j : ℝ) + 1 / 2)) : ℝ[X]).natDegree
      ≤ ∑ j ∈ S, (X - C ((j : ℝ) + 1 / 2) : ℝ[X]).natDegree :=
    natDegree_prod_le S _
  have h3 : ∑ j ∈ S, (X - C ((j : ℝ) + 1 / 2) : ℝ[X]).natDegree ≤ S.card := by
    calc ∑ j ∈ S, (X - C ((j : ℝ) + 1 / 2) : ℝ[X]).natDegree
        ≤ ∑ _j ∈ S, (1 : ℕ) :=
          sum_le_sum fun j _ => natDegree_X_sub_C_le _
      _ = S.card := by simp
  exact (h1.trans h2).trans h3

/-- Evaluation of the sign polynomial: it equals `±A` with `A > 0`, the sign
being `+` exactly when `v i = c`. -/
theorem eval_signPoly {v : ℕ → α} {c : α} {n : ℕ} {S : Finset ℕ}
    (hSsub : ∀ j ∈ S, j + 1 < n)
    (hS : ∀ j, j + 1 < n → (j ∈ S ↔ ¬ (v j = c ↔ v (j + 1) = c)))
    {i : ℕ} (hi : i < n) :
    ∃ A : ℝ, 0 < A ∧
      (signPoly v c S).eval (i : ℝ) = (if v i = c then A else -A) := by
  classical
  set f : ℕ → ℝ := fun j => (i : ℝ) - ((j : ℝ) + 1 / 2) with hf
  have hfne : ∀ j, f j ≠ 0 := by
    intro j hj
    have h1 : (2 : ℝ) * i = 2 * j + 1 := by
      have := hj; simp [hf] at this; linarith
    have h2 : ((2 * i : ℕ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 : 2 * i = 2 * j + 1 := by exact_mod_cast h2
    omega
  refine ⟨∏ j ∈ S, |f j|, prod_pos fun j _ => abs_pos.mpr (hfne j), ?_⟩
  have heval : (signPoly v c S).eval (i : ℝ)
      = ((if v 0 = c then 1 else -1) * (-1) ^ S.card) * ∏ j ∈ S, f j := by
    simp [signPoly, hf, eval_prod]
  -- Split the product at `i`: factors with `j < i` are positive,
  -- factors with `j ≥ i` are negative.
  have hsplit : ∏ j ∈ S, f j
      = (-1) ^ (S.filter (fun j => ¬ j < i)).card * ∏ j ∈ S, |f j| := by
    rw [← prod_filter_mul_prod_filter_not S (· < i) f,
      ← prod_filter_mul_prod_filter_not S (· < i) (fun j => |f j|)]
    have hlt : ∏ j ∈ S.filter (· < i), f j
        = ∏ j ∈ S.filter (· < i), |f j| := by
      apply prod_congr rfl
      intro j hj
      simp only [mem_filter] at hj
      have : (0 : ℝ) < f j := by
        simp only [hf]
        have hji : (j : ℝ) + 1 ≤ i := by
          have : j + 1 ≤ i := hj.2
          exact_mod_cast this
        linarith
      rw [abs_of_pos this]
    have hge : ∏ j ∈ S.filter (fun j => ¬ j < i), f j
        = (-1) ^ (S.filter (fun j => ¬ j < i)).card *
          ∏ j ∈ S.filter (fun j => ¬ j < i), |f j| := by
      rw [← prod_neg]
      apply prod_congr rfl
      intro j hj
      simp only [mem_filter] at hj
      have hle : i ≤ j := by omega
      have : f j < 0 := by
        simp only [hf]
        have : (i : ℝ) ≤ j := by exact_mod_cast hle
        linarith
      rw [abs_of_neg this, neg_neg]
    rw [hlt, hge]; ring
  rw [heval, hsplit]
  -- Sign bookkeeping via parity of switches before `i`.
  have hcard : (S.filter (· < i)).card + (S.filter (fun j => ¬ j < i)).card
      = S.card :=
    card_filter_add_card_filter_not (· < i) (s := S)
  have hind := indicator_iff_even_switches hS hi
  have hpow : (-1 : ℝ) ^ S.card * (-1) ^ (S.filter (fun j => ¬ j < i)).card
      = if Even (S.filter (· < i)).card then 1 else -1 := by
    rw [← pow_add]
    by_cases hev : Even (S.filter (· < i)).card
    · rw [if_pos hev]
      have hpar : Even (S.card + (S.filter (fun j => ¬ j < i)).card) := by
        have h : S.card + (S.filter (fun j => ¬ j < i)).card
            = (S.filter (· < i)).card
              + 2 * (S.filter (fun j => ¬ j < i)).card := by omega
        rw [h]; exact hev.add (even_two_mul _)
      rw [hpar.neg_pow]; simp
    · rw [if_neg hev]
      have hodd : Odd (S.filter (· < i)).card := Nat.not_even_iff_odd.mp hev
      have hpar : Odd (S.card + (S.filter (fun j => ¬ j < i)).card) := by
        have h : S.card + (S.filter (fun j => ¬ j < i)).card
            = (S.filter (· < i)).card
              + 2 * (S.filter (fun j => ¬ j < i)).card := by omega
        rw [h]; exact hodd.add_even (even_two_mul _)
      rw [hpar.neg_pow]; simp
  have hsign : ((if v 0 = c then (1 : ℝ) else -1) * (-1) ^ S.card)
        * (-1) ^ (S.filter (fun j => ¬ j < i)).card
      = if v i = c then 1 else -1 := by
    by_cases hv0 : v 0 = c <;> by_cases hev : Even (S.filter (· < i)).card
    · have hvi : v i = c := hind.mpr ⟨fun _ => hev, fun _ => hv0⟩
      rw [if_pos hv0, if_pos hvi, one_mul]
      exact hpow.trans (if_pos hev)
    · have hvi : ¬ v i = c := fun h => hev ((hind.mp h).mp hv0)
      rw [if_pos hv0, if_neg hvi, one_mul]
      exact hpow.trans (if_neg hev)
    · have hvi : ¬ v i = c := fun h => hv0 ((hind.mp h).mpr hev)
      rw [if_neg hv0, if_neg hvi]
      have h : (-1 * (-1) ^ S.card) * (-1) ^ (S.filter (fun j => ¬ j < i)).card
          = -((-1) ^ S.card * (-1) ^ (S.filter (fun j => ¬ j < i)).card) := by
        ring
      have h2 := hpow; rw [if_pos hev] at h2
      linear_combination -h2
    · have hvi : v i = c := by
        by_contra h
        have hiff : (v 0 = c) ↔ Even (S.filter (· < i)).card :=
          ⟨fun h0 => absurd h0 hv0, fun he => absurd he hev⟩
        exact h (hind.mpr hiff)
      rw [if_neg hv0, if_pos hvi]
      have h : (-1 * (-1) ^ S.card) * (-1) ^ (S.filter (fun j => ¬ j < i)).card
          = -((-1) ^ S.card * (-1) ^ (S.filter (fun j => ¬ j < i)).card) := by
        ring
      have h2 := hpow; rw [if_neg hev] at h2
      linear_combination -h2
  have hfin : ((if v 0 = c then (1 : ℝ) else -1) * (-1) ^ S.card)
        * ((-1) ^ (S.filter (fun j => ¬ j < i)).card * ∏ j ∈ S, |f j|)
      = (if v i = c then (1 : ℝ) else -1) * ∏ j ∈ S, |f j| := by
    rw [← mul_assoc, hsign]
  rw [hfin]
  by_cases hvi : v i = c <;> simp [hvi]

/-- **Moment uniqueness (§1).** If `v` has at most `R` indicator switches
per letter (i.e. at most `R+1` runs) and all moments `M_{c,d}`, `d ≤ R`,
of `w` agree with those of `v`, then `w` agrees with `v` at every position
`< n`, however many runs `w` has. -/
theorem eq_of_moments_eq {n R : ℕ} {v w : ℕ → α}
    (hswitch : ∀ c, BoundedSwitches v c n R)
    (hmom : ∀ c d, d ≤ R → moment v c n d = moment w c n d)
    {i : ℕ} (hi : i < n) : v i = w i := by
  by_contra hne
  obtain ⟨S, hSsub, hS, hScard⟩ := hswitch (v i)
  set P := signPoly v (v i) S with hP
  have hdeg : P.natDegree ≤ R :=
    (natDegree_signPoly_le v (v i) S).trans hScard
  -- Expand `P` in monomials and use moment equality.
  have hexp : ∀ k : ℕ, P.eval (k : ℝ)
      = ∑ d ∈ range (R + 1), P.coeff d * (k : ℝ) ^ d := by
    intro k
    have h := map_sum (Polynomial.evalRingHom (k : ℝ))
      (fun d => C (P.coeff d) * X ^ d) (range (R + 1))
    rw [← as_sum_range_C_mul_X_pow' P (n := R + 1) (by omega)] at h
    simpa using h
  have hsum : ∑ k ∈ range n, P.eval (k : ℝ) * (ind v (v i) k - ind w (v i) k) = 0 := by
    have step1 : ∑ k ∈ range n, P.eval (k : ℝ) * (ind v (v i) k - ind w (v i) k)
        = ∑ d ∈ range (R + 1), P.coeff d *
            (moment v (v i) n d - moment w (v i) n d) := by
      have hterm : ∀ k : ℕ, P.eval (k : ℝ) * (ind v (v i) k - ind w (v i) k)
          = ∑ d ∈ range (R + 1),
              P.coeff d * ((ind v (v i) k - ind w (v i) k) * (k : ℝ) ^ d) := by
        intro k
        rw [hexp k, Finset.sum_mul]
        apply sum_congr rfl
        intro d _
        ring
      rw [sum_congr rfl (fun k _ => hterm k), Finset.sum_comm]
      apply sum_congr rfl
      intro d _
      simp only [moment, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      ring
    rw [step1]
    apply sum_eq_zero
    intro d hd
    rw [mem_range] at hd
    rw [hmom (v i) d (by omega), sub_self, mul_zero]
  -- Every term is nonnegative, but the term at `i` is strictly positive.
  have hnonneg : ∀ k ∈ range n,
      0 ≤ P.eval (k : ℝ) * (ind v (v i) k - ind w (v i) k) := by
    intro k hk
    rw [mem_range] at hk
    obtain ⟨A, hA, hev⟩ := eval_signPoly hSsub hS hk
    by_cases hvk : v k = v i
    · rw [hev, if_pos hvk]
      apply mul_nonneg hA.le
      have h1 : ind v (v i) k = 1 := by simp [ind, hvk]
      have h2 : ind w (v i) k ≤ 1 := by
        unfold ind; split <;> norm_num
      linarith
    · rw [hev, if_neg hvk]
      have h1 : ind v (v i) k = 0 := by simp [ind, hvk]
      have h2 : 0 ≤ ind w (v i) k := by
        unfold ind; split <;> norm_num
      have : ind v (v i) k - ind w (v i) k ≤ 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) this
  have hpos : 0 < P.eval (i : ℝ) * (ind v (v i) i - ind w (v i) i) := by
    obtain ⟨A, hA, hev⟩ := eval_signPoly hSsub hS hi
    rw [hev, if_pos rfl]
    have h1 : ind v (v i) i = 1 := by simp [ind]
    have h2 : ind w (v i) i = 0 := by
      have hwi : ¬ w i = v i := fun h => hne h.symm
      simp [ind, hwi]
    rw [h1, h2]
    simpa using hA
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i
    (mem_range.mpr hi)
  linarith

end BoundedRunsMoment
