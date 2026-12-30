/-
Six open double caps cover S², each containing no orthogonal pair.

Source: `adjacent-math/open-orthogonality-coloring/paper/ExactSphereOpenChromaticNumber.md`,
Section 3 ("Six explicit open labels cover S²").

Scope: only the upper-bound construction of §3 is formalized.  For the six
axes `(2,±1,0)/√5`, `(0,2,±1)/√5`, `(±1,0,2)/√5` the open double cap
`U_v = {x ∈ S² : |v·x| > 1/√2}` is open in S², contains no orthogonal pair,
and the six caps cover S².  To avoid square roots the axes are used
unnormalized: for `w` with `w·w = 5`, the cap is `{x ∈ S² : 5/2 < (w·x)²}`,
which is the same set since `|v·x| > 1/√2 ⟺ (w·x)²/5 > 1/2`.

Not formalized: the multiplicity lemma (§1), the quadratic lower bound
`c_n ≥ n(n+1)/2` and hence minimality of six (§2), and the
higher-dimensional estimates (§4).  The covering estimate
`max(a+b/2, b+c/2, c+a/2) ≥ √3/2` for `a²+b²+c² = 1`, `a,b,c ≥ 0` is proved
directly by the largest-coordinate case analysis instead of the paper's
polytope vertex argument; the statement proved is the same.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace OpenOrthogonality

/-- Dot product on `ℝ³`, written out in coordinates. -/
def dot (x y : Fin 3 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

theorem dot_comm (x y : Fin 3 → ℝ) : dot x y = dot y x := by
  simp only [dot]; ring

theorem dot_sub_left (x y z : Fin 3 → ℝ) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply]; ring

theorem dot_sub_right (x y z : Fin 3 → ℝ) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply]; ring

theorem dot_smul_left (a : ℝ) (x y : Fin 3 → ℝ) : dot (a • x) y = a * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

theorem dot_smul_right (a : ℝ) (x y : Fin 3 → ℝ) : dot x (a • y) = a * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

/-- Cauchy–Schwarz for the coordinate dot product. -/
theorem dot_sq_le (x y : Fin 3 → ℝ) : dot x y ^ 2 ≤ dot x x * dot y y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x i) (fun i => y i)
  simp only [Fin.sum_univ_three] at h
  have e1 : dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := rfl
  have e2 : dot x x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by simp only [dot]; ring
  have e3 : dot y y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by simp only [dot]; ring
  rw [e1, e2, e3]
  nlinarith [h]

/-- The unit sphere S² as a subtype of `ℝ³`. -/
abbrev Sphere : Type := {x : Fin 3 → ℝ // dot x x = 1}

/-- The open double cap around the axis `w` (unnormalized, `w·w = 5`):
`{x ∈ S² : 5/2 < (w·x)²}`, i.e. `|v·x| > 1/√2` for `v = w/√5`. -/
def cap (w : Fin 3 → ℝ) : Set Sphere := {x | 5 / 2 < dot w x.1 ^ 2}

/-- The six axes of §3, unnormalized: `(2,±1,0)`, `(0,2,±1)`, `(±1,0,2)`. -/
def IsAxis (w : Fin 3 → ℝ) : Prop :=
  (∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ w = ![2 * s, t, 0]) ∨
  (∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ w = ![0, 2 * s, t]) ∨
  (∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ w = ![t, 0, 2 * s])

theorem IsAxis.dot_self {w : Fin 3 → ℝ} (hw : IsAxis w) : dot w w = 5 := by
  rcases hw with ⟨s, t, hs, ht, rfl⟩ | ⟨s, t, hs, ht, rfl⟩ | ⟨s, t, hs, ht, rfl⟩ <;>
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    norm_num [dot]

/-- Each double cap is open in S². -/
theorem isOpen_cap (w : Fin 3 → ℝ) : IsOpen (cap w) := by
  have hcont : Continuous fun x : Sphere => dot w x.1 ^ 2 := by
    have h : Continuous fun x : Sphere => dot w x.1 := by
      have hc : ∀ i : Fin 3, Continuous fun x : Sphere => x.1 i :=
        fun i => (continuous_apply i).comp continuous_subtype_val
      simp only [dot]
      exact ((continuous_const.mul (hc 0)).add (continuous_const.mul (hc 1))).add
        (continuous_const.mul (hc 2))
    exact h.pow 2
  exact isOpen_lt continuous_const hcont

/-- A double cap around an axis with `w·w = 5` contains no orthogonal pair:
for `x, y` in the cap, `x·y ≠ 0`.  This is the Cauchy–Schwarz argument of §3
applied to the components perpendicular to `w`. -/
theorem dot_ne_zero_of_mem_cap {w : Fin 3 → ℝ} (hw : dot w w = 5)
    {x y : Sphere} (hx : x ∈ cap w) (hy : y ∈ cap w) : dot x.1 y.1 ≠ 0 := by
  -- Perpendicular components of `x` and `y` relative to `w`.
  set α := dot w x.1 with hα
  set β := dot w y.1 with hβ
  have hx2 : dot x.1 x.1 = 1 := x.2
  have hy2 : dot y.1 y.1 = 1 := y.2
  have hα2 : 5 / 2 < α ^ 2 := hx
  have hβ2 : 5 / 2 < β ^ 2 := hy
  -- `α² ≤ 5` and `β² ≤ 5` by Cauchy–Schwarz.
  have hαle : α ^ 2 ≤ 5 := by
    have h := dot_sq_le w x.1
    rw [hw, hx2] at h
    linarith
  have hβle : β ^ 2 ≤ 5 := by
    have h := dot_sq_le w y.1
    rw [hw, hy2] at h
    linarith
  -- Gram/Cauchy–Schwarz for the perpendicular parts:
  -- `(5 (x·y) - αβ)² ≤ (5 - α²)(5 - β²)`.
  have hgram : (5 * dot x.1 y.1 - α * β) ^ 2 ≤ (5 - α ^ 2) * (5 - β ^ 2) := by
    have h := dot_sq_le (x.1 - (α / 5) • w) (y.1 - (β / 5) • w)
    have e1 : dot (x.1 - (α / 5) • w) (y.1 - (β / 5) • w)
        = dot x.1 y.1 - α * β / 5 := by
      simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]
      rw [dot_comm x.1 w, hw, ← hα, ← hβ]
      ring
    have e2 : dot (x.1 - (α / 5) • w) (x.1 - (α / 5) • w) = 1 - α ^ 2 / 5 := by
      simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]
      rw [dot_comm x.1 w, hw, hx2, ← hα]
      ring
    have e3 : dot (y.1 - (β / 5) • w) (y.1 - (β / 5) • w) = 1 - β ^ 2 / 5 := by
      simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]
      rw [dot_comm y.1 w, hw, hy2, ← hβ]
      ring
    rw [e1, e2, e3] at h
    nlinarith [h]
  -- But `|αβ| > 5/2` while `(5-α²)(5-β²) < 25/4`, so `5 (x·y) ≠ 0`.
  intro hxy
  rw [hxy] at hgram
  have hprod : (5 - α ^ 2) * (5 - β ^ 2) < 25 / 4 := by
    nlinarith [hα2, hβ2, hαle, hβle,
      mul_pos (show (0:ℝ) < α ^ 2 - 5 / 2 by linarith)
        (show (0:ℝ) < β ^ 2 - 5 / 2 by linarith)]
  have hab : 25 / 4 < (α * β) ^ 2 := by
    nlinarith [hα2, hβ2, sq_nonneg (α ^ 2 - β ^ 2),
      mul_pos (show (0:ℝ) < α ^ 2 - 5 / 2 by linarith)
        (show (0:ℝ) < β ^ 2 - 5 / 2 by linarith)]
  nlinarith [hgram, hprod, hab]

/-- Key estimate of §3: if `a` is the largest of `a, b, c ≥ 0`, then
`3(a²+b²+c²) ≤ 4(a+b/2)²` or `3(a²+b²+c²) ≤ 4(c+a/2)²`.
Cyclically this gives `max(a+b/2, b+c/2, c+a/2)² ≥ 3/4` on the sphere. -/
theorem key_estimate {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : b ≤ a) (hac : c ≤ a) :
    3 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 4 * (a + b / 2) ^ 2 ∨
    3 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 4 * (c + a / 2) ^ 2 := by
  by_cases h : c ≤ (a + b) / 2
  · left
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show (0:ℝ) ≤ a + 11 * b by linarith),
      mul_nonneg (sub_nonneg.mpr h) (show (0:ℝ) ≤ (a + b) / 2 + c by linarith)]
  · right
    push Not at h
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 11 * c - 5 * a by linarith)
        (sub_nonneg.mpr hac),
      mul_pos (show (0:ℝ) < 2 * c - a - b by linarith)
        (show (0:ℝ) < 2 * c - a + b by linarith)]

/-- Sign choice: every real `t` has a sign `s ∈ {1, -1}` with `s * t = |t|`. -/
theorem exists_sign_mul (t : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * t = |t| := by
  by_cases ht : 0 ≤ t
  · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg ht]⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg (lt_of_not_ge ht)]; ring⟩

/-- The six double caps cover S². -/
theorem exists_axis_mem_cap (x : Sphere) :
    ∃ w : Fin 3 → ℝ, IsAxis w ∧ x ∈ cap w := by
  set a := |x.1 0| with ha
  set b := |x.1 1| with hb
  set c := |x.1 2| with hc
  have hsphere : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have h := x.2
    simp only [dot] at h
    rw [ha, hb, hc, sq_abs, sq_abs, sq_abs]
    linarith [h]
  obtain ⟨s0, hs0, h0⟩ := exists_sign_mul (x.1 0)
  obtain ⟨s1, hs1, h1⟩ := exists_sign_mul (x.1 1)
  obtain ⟨s2, hs2, h2⟩ := exists_sign_mul (x.1 2)
  have ha0 : 0 ≤ a := ha.symm ▸ abs_nonneg _
  have hb0 : 0 ≤ b := hb.symm ▸ abs_nonneg _
  have hc0 : 0 ≤ c := hc.symm ▸ abs_nonneg _
  replace h0 : s0 * x.1 0 = a := h0.trans ha.symm
  replace h1 : s1 * x.1 1 = b := h1.trans hb.symm
  replace h2 : s2 * x.1 2 = c := h2.trans hc.symm
  -- In each case the largest absolute coordinate determines which of the
  -- three quantities `a+b/2`, `b+c/2`, `c+a/2` (cyclically) is large, and the
  -- matching signed axis has dot product `2a+b`, `2b+c`, `2c+a`, `a+2c`,
  -- `b+2c` or `c+2a` with `x`, whose square is at least `3 > 5/2`.
  rcases le_total b a with hba | hab
  · rcases le_total c a with hca | hac
    · -- `a` largest
      rcases @key_estimate a b c ha0 hb0 hc0 hba hca with h | h
      · refine ⟨![2 * s0, s1, 0], Or.inl ⟨s0, s1, hs0, hs1, rfl⟩, ?_⟩
        have e : dot ![2 * s0, s1, 0] x.1 = 2 * a + b := by
          simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          linear_combination 2 * h0 + h1
        show 5 / 2 < dot ![2 * s0, s1, 0] x.1 ^ 2
        rw [e]; nlinarith [h, hsphere]
      · refine ⟨![s0, 0, 2 * s2], Or.inr (Or.inr ⟨s2, s0, hs2, hs0, rfl⟩), ?_⟩
        have e : dot ![s0, 0, 2 * s2] x.1 = a + 2 * c := by
          simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          linear_combination h0 + 2 * h2
        show 5 / 2 < dot ![s0, 0, 2 * s2] x.1 ^ 2
        rw [e]; nlinarith [h, hsphere]
    · -- `c` largest (`a ≤ c`, `b ≤ a`)
      rcases @key_estimate c a b hc0 ha0 hb0 hac (le_trans hba hac) with h | h
      · refine ⟨![s0, 0, 2 * s2], Or.inr (Or.inr ⟨s2, s0, hs2, hs0, rfl⟩), ?_⟩
        have e : dot ![s0, 0, 2 * s2] x.1 = a + 2 * c := by
          simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          linear_combination h0 + 2 * h2
        show 5 / 2 < dot ![s0, 0, 2 * s2] x.1 ^ 2
        rw [e]; nlinarith [h, hsphere]
      · refine ⟨![0, 2 * s1, s2], Or.inr (Or.inl ⟨s1, s2, hs1, hs2, rfl⟩), ?_⟩
        have e : dot ![0, 2 * s1, s2] x.1 = 2 * b + c := by
          simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          linear_combination 2 * h1 + h2
        show 5 / 2 < dot ![0, 2 * s1, s2] x.1 ^ 2
        rw [e]; nlinarith [h, hsphere]
  · rcases le_total c b with hcb | hbc
    · -- `b` largest
      rcases @key_estimate b c a hb0 hc0 ha0 hcb hab with h | h
      · refine ⟨![0, 2 * s1, s2], Or.inr (Or.inl ⟨s1, s2, hs1, hs2, rfl⟩), ?_⟩
        have e : dot ![0, 2 * s1, s2] x.1 = 2 * b + c := by
          simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          linear_combination 2 * h1 + h2
        show 5 / 2 < dot ![0, 2 * s1, s2] x.1 ^ 2
        rw [e]; nlinarith [h, hsphere]
      · refine ⟨![2 * s0, s1, 0], Or.inl ⟨s0, s1, hs0, hs1, rfl⟩, ?_⟩
        have e : dot ![2 * s0, s1, 0] x.1 = 2 * a + b := by
          simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          linear_combination 2 * h0 + h1
        show 5 / 2 < dot ![2 * s0, s1, 0] x.1 ^ 2
        rw [e]; nlinarith [h, hsphere]
    · -- `c` largest (`b ≤ c`, `a ≤ b`)
      rcases @key_estimate c a b hc0 ha0 hb0 (le_trans hab hbc) hbc with h | h
      · refine ⟨![s0, 0, 2 * s2], Or.inr (Or.inr ⟨s2, s0, hs2, hs0, rfl⟩), ?_⟩
        have e : dot ![s0, 0, 2 * s2] x.1 = a + 2 * c := by
          simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          linear_combination h0 + 2 * h2
        show 5 / 2 < dot ![s0, 0, 2 * s2] x.1 ^ 2
        rw [e]; nlinarith [h, hsphere]
      · refine ⟨![0, 2 * s1, s2], Or.inr (Or.inl ⟨s1, s2, hs1, hs2, rfl⟩), ?_⟩
        have e : dot ![0, 2 * s1, s2] x.1 = 2 * b + c := by
          simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          linear_combination 2 * h1 + h2
        show 5 / 2 < dot ![0, 2 * s1, s2] x.1 ^ 2
        rw [e]; nlinarith [h, hsphere]

/-- **Main theorem (§3 upper bound).**  The six open double caps around the
axes `(2,±1,0)`, `(0,2,±1)`, `(±1,0,2)` (unnormalized) cover S², and each
cap contains no orthogonal pair. -/
theorem six_open_double_caps_cover :
    (∀ x : Sphere, ∃ w : Fin 3 → ℝ, IsAxis w ∧ x ∈ cap w) ∧
    (∀ w : Fin 3 → ℝ, IsAxis w → IsOpen (cap w) ∧
      ∀ x y : Sphere, x ∈ cap w → y ∈ cap w → dot x.1 y.1 ≠ 0) :=
  ⟨exists_axis_mem_cap, fun w hw =>
    ⟨isOpen_cap w, fun x y hx hy => dot_ne_zero_of_mem_cap hw.dot_self hx hy⟩⟩

end OpenOrthogonality
