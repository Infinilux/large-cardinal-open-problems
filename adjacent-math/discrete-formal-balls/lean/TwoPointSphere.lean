/-
Formalization of the first construction in
`adjacent-math/discrete-formal-balls/paper/CompactSphereCounterexample.md`
("Compact two-point spheres do not imply quasialgebraicity").

Scope: only the metric and the two-point sphere characterization.
The dcpo / quasialgebraicity argument (and the dyadic-scale variant)
is NOT formalized.

Indexing: the paper indexes coordinates from 1, with `t_i = 4^{-i}`.
Here coordinates are indexed from 0, so coordinate `i` is the paper's
coordinate `i + 1` and `t i = 4^{-(i+1)}`.  The prefix cylinder at
radius `t i` fixes coordinates `0, …, i` (the paper's `1, …, i+1`).
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Set.Card

namespace DiscreteFormalBalls

/-- The space `X = ℤ^ℕ` of integer sequences. -/
abbrev X := ℕ → ℤ

/-- The admissible radius at coordinate `i`: `t i = 4^{-(i+1)}`. -/
noncomputable def t (i : ℕ) : ℝ := (1 / 4 : ℝ) ^ (i + 1)

/-- The `i`-th summand of the metric: `t i * min |x_i - y_i| 2`. -/
noncomputable def term (x y : X) (i : ℕ) : ℝ :=
  t i * min |(x i : ℝ) - y i| 2

/-- The metric `d(x, y) = ∑_i t_i min(|x_i - y_i|, 2)`. -/
noncomputable def d (x y : X) : ℝ := ∑' i, term x y i

/-- The prefix cylinder fixing coordinates `0, …, i` to those of `x`. -/
def cylinder (x : X) (i : ℕ) : Set X := {y | ∀ j ≤ i, y j = x j}

lemma t_pos (i : ℕ) : 0 < t i := by
  unfold t; positivity

lemma t_add (i k : ℕ) : t (i + k) = t i * (1 / 4 : ℝ) ^ k := by
  unfold t
  rw [show i + k + 1 = (i + 1) + k from by ring, pow_add]

lemma t_succ (i : ℕ) : t (i + 1) = t i / 4 := by
  rw [t_add i 1]; ring

/-- Radii strictly decrease: `j < i` implies `t i < t j`. -/
lemma t_lt_of_lt {j i : ℕ} (h : j < i) : t i < t j := by
  have h1 : t i ≤ t (j + 1) := by
    rw [show i = (j + 1) + (i - (j + 1)) from by omega, t_add]
    have hle : (1 / 4 : ℝ) ^ (i - (j + 1)) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [t_pos (j + 1)]
  rw [t_succ] at h1
  linarith [t_pos j]

lemma term_nonneg (x y : X) (i : ℕ) : 0 ≤ term x y i := by
  unfold term
  exact mul_nonneg (le_of_lt (t_pos i)) (le_min (abs_nonneg _) (by norm_num))

lemma term_le (x y : X) (i : ℕ) : term x y i ≤ 2 * t i := by
  unfold term
  have h := min_le_right |(x i : ℝ) - y i| 2
  nlinarith [t_pos i]

lemma summable_term (x y : X) : Summable (term x y) := by
  apply Summable.of_nonneg_of_le (fun i => term_nonneg x y i) _ 
    ((summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num)
      (show (1/4:ℝ) < 1 by norm_num)).mul_left (1/2))
  intro i
  refine le_trans (term_le x y i) ?_
  rw [t, pow_succ]
  ring_nf
  exact le_refl _

lemma le_d (x y : X) (i : ℕ) : term x y i ≤ d x y :=
  (summable_term x y).le_tsum i (fun j _ => term_nonneg x y j)

/-- A differing coordinate costs at least its radius. -/
lemma t_le_term_of_ne {x y : X} {i : ℕ} (h : x i ≠ y i) : t i ≤ term x y i := by
  have h1 : (1 : ℝ) ≤ |(x i : ℝ) - y i| := by
    have hz : (1 : ℤ) ≤ |x i - y i| := by
      have hpos : 0 < |x i - y i| := abs_pos.mpr (sub_ne_zero.mpr h)
      omega
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|x i - y i| : ℤ) : ℝ) := by exact_mod_cast hz
    push_cast at h2
    exact h2
  unfold term
  have hmin : (1 : ℝ) ≤ min |(x i : ℝ) - y i| 2 := le_min h1 (by norm_num)
  nlinarith [t_pos i]

/-- A coordinate differing by at least two costs at least twice its radius. -/
lemma two_t_le_term_of_two_le {x y : X} {i : ℕ}
    (h : 2 ≤ |(x i : ℝ) - y i|) : 2 * t i ≤ term x y i := by
  unfold term
  rw [min_eq_right h]
  ring_nf
  exact le_refl _

lemma term_eq_zero_of_eq {x y : X} {i : ℕ} (h : y i = x i) : term x y i = 0 := by
  unfold term
  rw [h]
  simp

/-- The tail beyond coordinate `i` costs at most `(2/3) * t i`. -/
lemma d_le_of_agree_le {x y : X} {i : ℕ} (h : ∀ j ≤ i, y j = x j) :
    d x y ≤ 2 / 3 * t i := by
  have hsplit := (summable_term x y).sum_add_tsum_nat_add (i + 1)
  have hfin : ∑ j ∈ Finset.range (i + 1), term x y j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    exact term_eq_zero_of_eq (h j (by omega))
  rw [hfin, zero_add] at hsplit
  show d x y ≤ 2 / 3 * t i
  unfold d
  rw [← hsplit]
  have hbound : (∑' k, term x y (k + (i + 1)))
      ≤ ∑' k, (t i / 2) * (1 / 4 : ℝ) ^ k := by
    apply Summable.tsum_le_tsum
    · intro k
      refine le_trans (term_le x y _) ?_
      rw [show k + (i + 1) = (i + 1) + k from by ring, t_add, t_succ]
      ring_nf
      exact le_refl _
    · exact (summable_nat_add_iff (i + 1)).mpr (summable_term x y)
    · exact (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num)
        (show (1/4:ℝ) < 1 by norm_num)).mul_left (t i / 2)
  refine le_trans hbound ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have := t_pos i
  field_simp
  linarith

lemma d_lt_of_agree_le {x y : X} {i : ℕ} (h : ∀ j ≤ i, y j = x j) :
    d x y < t i := by
  have h1 := d_le_of_agree_le h
  have h2 := t_pos i
  linarith

/-! ### `d` is a metric -/

lemma d_nonneg (x y : X) : 0 ≤ d x y :=
  tsum_nonneg (term_nonneg x y)

lemma d_self (x : X) : d x x = 0 := by
  unfold d
  simp [term]

lemma d_eq_zero_iff {x y : X} : d x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      push Not at hc
      exact hne (funext hc)
    have h1 : t i ≤ d x y := le_trans (t_le_term_of_ne hi) (le_d x y i)
    rw [h] at h1
    linarith [t_pos i]
  · intro h; rw [h]; exact d_self y

lemma d_comm (x y : X) : d x y = d y x := by
  unfold d term
  apply tsum_congr
  intro i
  rw [abs_sub_comm]

lemma d_triangle (x y z : X) : d x z ≤ d x y + d y z := by
  have hterm : ∀ i, term x z i ≤ term x y i + term y z i := by
    intro i
    unfold term
    have htri : |(x i : ℝ) - z i| ≤ |(x i : ℝ) - y i| + |(y i : ℝ) - z i| := by
      exact abs_sub_le (x i : ℝ) (y i) (z i)
    have hmin : min |(x i : ℝ) - z i| 2
        ≤ min |(x i : ℝ) - y i| 2 + min |(y i : ℝ) - z i| 2 := by
      by_cases h1 : (2 : ℝ) ≤ |(x i : ℝ) - y i|
      · rw [min_eq_right h1]
        have := min_le_right |(x i : ℝ) - z i| 2
        have := le_min (abs_nonneg ((y i : ℝ) - z i)) (show (0:ℝ) ≤ 2 by norm_num)
        -- min |y-z| 2 ≥ 0
        have hnn : 0 ≤ min |(y i : ℝ) - z i| 2 :=
          le_min (abs_nonneg _) (by norm_num)
        linarith [min_le_right |(x i : ℝ) - z i| 2]
      · by_cases h2 : (2 : ℝ) ≤ |(y i : ℝ) - z i|
        · rw [min_eq_right h2]
          have hnn : 0 ≤ min |(x i : ℝ) - y i| 2 :=
            le_min (abs_nonneg _) (by norm_num)
          linarith [min_le_right |(x i : ℝ) - z i| 2]
        · push Not at h1 h2
          rw [min_eq_left (le_of_lt h1), min_eq_left (le_of_lt h2)]
          exact le_trans (min_le_left _ _) htri
    have ht := le_of_lt (t_pos i)
    calc t i * min |(x i : ℝ) - z i| 2
        ≤ t i * (min |(x i : ℝ) - y i| 2 + min |(y i : ℝ) - z i| 2) :=
          mul_le_mul_of_nonneg_left hmin ht
      _ = t i * min |(x i : ℝ) - y i| 2 + t i * min |(y i : ℝ) - z i| 2 := by ring
  unfold d
  rw [← (summable_term x y).tsum_add (summable_term y z)]
  exact Summable.tsum_le_tsum hterm (summable_term x z)
    ((summable_term x y).add (summable_term y z))

/-! ### Balls and the two-point sphere -/

/-- The open ball of radius `t i` is exactly the prefix cylinder. -/
theorem openBall_eq_cylinder (x : X) (i : ℕ) :
    {y | d x y < t i} = cylinder x i := by
  ext y
  constructor
  · intro hy j hj
    by_contra hne
    have h1 : t j ≤ d x y :=
      le_trans (t_le_term_of_ne (fun h => hne h.symm)) (le_d x y j)
    have h2 : t i ≤ t j := by
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (t_lt_of_lt hlt)
    simp only [Set.mem_ofPred_eq] at hy
    linarith
  · intro hy
    exact d_lt_of_agree_le hy

/-- Distance from `x` to either shift `x ± e_i` is exactly `t i`. -/
lemma d_shift (x : X) (i : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    d x (x + Pi.single i s) = t i := by
  unfold d
  rw [tsum_eq_single i]
  · unfold term
    have h1 : ((x + Pi.single i s : X) i : ℝ) = x i + s := by
      simp only [Pi.add_apply, Pi.single_eq_same]
      push_cast
      ring
    rw [h1]
    have h2 : |(x i : ℝ) - (x i + s)| = 1 := by
      rcases hs with rfl | rfl <;> simp
    rw [h2]
    simp
  · intro j hj
    apply term_eq_zero_of_eq
    simp [Pi.single_eq_of_ne hj]

/-- The closed ball of radius `t i` is the cylinder plus the two shifts. -/
theorem closedBall_eq_cylinder_union (x : X) (i : ℕ) :
    {y | d x y ≤ t i}
      = cylinder x i ∪ {x + Pi.single i 1, x - Pi.single i 1} := by
  ext y
  constructor
  · intro hy
    simp only [Set.mem_ofPred_eq] at hy
    by_cases hi : y i = x i
    · left
      intro j hj
      by_contra hne
      have h1 : t j ≤ d x y :=
        le_trans (t_le_term_of_ne (fun h => hne h.symm)) (le_d x y j)
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact hne hi
      · have h2 : t i < t j := t_lt_of_lt hlt
        linarith
    · right
      -- `y` agrees with `x` at every coordinate other than `i`:
      -- term `i` already costs `t i`, so any other difference overflows.
      have hagree : ∀ j ≠ i, y j = x j := by
        intro j hj
        by_contra hne
        have hsum : term x y i + term x y j ≤ d x y := by
          have h := (summable_term x y).sum_le_tsum {i, j}
            (fun k _ => term_nonneg x y k)
          rwa [Finset.sum_pair (Ne.symm hj)] at h
        have hti : t i ≤ term x y i :=
          t_le_term_of_ne (fun h => hi h.symm)
        have htj : t j ≤ term x y j :=
          t_le_term_of_ne (fun h => hne h.symm)
        have := t_pos j
        linarith
      -- At coordinate `i`, `y` differs by exactly one.
      have hdiff : y i = x i + 1 ∨ y i = x i - 1 := by
        have hlt : |(x i : ℝ) - y i| < 2 := by
          by_contra hc
          push Not at hc
          have h1 : 2 * t i ≤ d x y :=
            le_trans (two_t_le_term_of_two_le hc) (le_d x y i)
          have := t_pos i
          linarith
        have hne : y i - x i ≠ 0 := sub_ne_zero.mpr hi
        have habs : |y i - x i| = 1 := by
          have h2 : |y i - x i| < 2 := by
            have hz : ((|y i - x i| : ℤ) : ℝ) < 2 := by
              rw [Int.cast_abs, Int.cast_sub]
              have : |(y i : ℝ) - x i| = |(x i : ℝ) - y i| := abs_sub_comm _ _
              rw [this]; exact hlt
            exact_mod_cast hz
          have hpos : 0 < |y i - x i| := abs_pos.mpr hne
          omega
        rcases eq_or_eq_neg_of_abs_eq habs with h | h <;> omega
      rcases hdiff with h | h
      · left
        funext j
        by_cases hj : j = i
        · subst hj; simp [h]
        · simp [Pi.single_eq_of_ne hj, hagree j hj]
      · right
        funext j
        by_cases hj : j = i
        · subst hj; simp [h]
        · simp [Pi.single_eq_of_ne hj, hagree j hj]
  · intro hy
    rcases hy with hy | hy
    · exact le_of_lt (d_lt_of_agree_le hy)
    · rcases hy with rfl | rfl
      · show d x (x + Pi.single i 1) ≤ t i
        rw [d_shift x i 1 (Or.inl rfl)]
      · have h : x - Pi.single i (1 : ℤ) = x + Pi.single i (-1) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [sub_eq_add_neg]
          · simp [Pi.single_eq_of_ne hj]
        rw [h]
        show d x (x + Pi.single i (-1)) ≤ t i
        rw [d_shift x i (-1) (Or.inr rfl)]

/-- The sphere of radius `t i` consists of precisely the two shifts. -/
theorem sphere_eq_pair (x : X) (i : ℕ) :
    {y | d x y = t i} = {x + Pi.single i 1, x - Pi.single i 1} := by
  ext y
  constructor
  · intro hy
    have hle : y ∈ {y | d x y ≤ t i} := le_of_eq hy
    rw [closedBall_eq_cylinder_union] at hle
    rcases hle with hcyl | hpair
    · exfalso
      have hlt : d x y < t i := d_lt_of_agree_le hcyl
      rw [hy] at hlt
      exact lt_irrefl _ hlt
    · exact hpair
  · intro hy
    rcases hy with rfl | rfl
    · exact d_shift x i 1 (Or.inl rfl)
    · have h : x - Pi.single i (1 : ℤ) = x + Pi.single i (-1) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [sub_eq_add_neg]
        · simp [Pi.single_eq_of_ne hj]
      rw [h]
      exact d_shift x i (-1) (Or.inr rfl)

/-- The sphere has exactly two points. -/
theorem sphere_ncard (x : X) (i : ℕ) :
    {y | d x y = t i}.ncard = 2 := by
  rw [sphere_eq_pair]
  apply Set.ncard_pair
  intro h
  have hi := congrFun h i
  simp at hi
  omega

end DiscreteFormalBalls
