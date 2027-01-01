/-
Formalization of one elementary step from
`adjacent-math/chebyshev-lebesgue/paper/UniqueTransitions.md`, §1:

  aₙ = (π / 2n) * Σ_{m=1}^{n-1} cot (mπ / 2n)

is strictly increasing in n for n ≥ 2.  This is the term `h * P_{n-1}`
(with `h = π / 2n`) in the paper's exact identity
`Fₙ = h * P_{n-1} - R(h)`.  The proof follows the paper: for fixed `m`,
`h ↦ h * cot (m * h)` is strictly decreasing in `h` (equivalently
`t ↦ t * cot t` is strictly decreasing on `(0, π/2)`, since its derivative
is `(sin t * cos t - t) / sin² t < 0`), so passing from `n` to `n + 1`
increases every previously present term, and the new term is positive.

This is one component of the whole-problem formalization of
`UniqueTransitions.md`: the curvature identity, the estimates on
`R(h)`, and the unique-transition theorem are in `ClR`, `ClRPos`
and `ClMain`.  `cot` is written as `cos / sin`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Real Finset

namespace ChebyshevLebesgue

/-- The auxiliary function `ψ t = t * cot t`. -/
noncomputable def psi (t : ℝ) : ℝ := t * cos t / sin t

/-- `aₙ = (π / 2n) * Σ_{m=1}^{n-1} cot (mπ / 2n)`, with `cot = cos / sin`. -/
noncomputable def a (n : ℕ) : ℝ :=
  (π / (2 * n)) * ∑ m ∈ Finset.Ico 1 n, cos (m * π / (2 * n)) / sin (m * π / (2 * n))

/-- The `m`-th summand of `aₙ`, including the prefactor. -/
noncomputable def term (n m : ℕ) : ℝ :=
  (π / (2 * n)) * (cos (m * π / (2 * n)) / sin (m * π / (2 * n)))

lemma a_eq_sum_term (n : ℕ) : a n = ∑ m ∈ Finset.Ico 1 n, term n m := by
  rw [a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => rfl

/-- Derivative of `ψ t = t * cot t` on `(0, π/2)` is negative:
`ψ' t = (sin t * cos t - t) / sin² t < 0` since `sin (2t) < 2t`. -/
lemma deriv_psi_neg {t : ℝ} (ht : t ∈ Set.Ioo 0 (π / 2)) :
    deriv psi t < 0 := by
  obtain ⟨ht0, ht1⟩ := ht
  have hsin : 0 < sin t :=
    sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hsin_ne : sin t ≠ 0 := ne_of_gt hsin
  have h1 : HasDerivAt (fun t => t * cos t) (cos t - t * sin t) t := by
    have h := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
    convert h using 1
    ring
  have h2 := h1.div (Real.hasDerivAt_sin t) hsin_ne
  have hnum : (cos t - t * sin t) * sin t - t * cos t * cos t
      = sin t * cos t - t := by
    have h := Real.sin_sq_add_cos_sq t
    have : (cos t - t * sin t) * sin t - t * cos t * cos t
        = sin t * cos t - t * (sin t ^ 2 + cos t ^ 2) := by ring
    rw [this, h]; ring
  have hderiv : deriv psi t = (sin t * cos t - t) / sin t ^ 2 := by
    have h := h2.deriv
    rw [hnum] at h
    exact h
  rw [hderiv]
  have hlt : sin t * cos t < t := by
    have h := Real.sin_lt (show (0:ℝ) < 2 * t by linarith)
    rw [Real.sin_two_mul] at h
    linarith
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- `t ↦ t * cot t` is strictly decreasing on `(0, π/2)`. -/
lemma strictAntiOn_psi : StrictAntiOn psi (Set.Ioo 0 (π / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 (π / 2))
  · apply ContinuousOn.div
    · exact continuousOn_id.mul Real.continuous_cos.continuousOn
    · exact Real.continuous_sin.continuousOn
    · intro t ht
      exact ne_of_gt (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [pi_pos, ht.2]))
  · intro t ht
    rw [interior_Ioo] at ht
    exact deriv_psi_neg ht

/-- For `1 ≤ m < n`, the argument `mπ / 2n` lies in `(0, π/2)`. -/
lemma arg_mem_Ioo {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (m : ℝ) * π / (2 * n) ∈ Set.Ioo 0 (π / 2) := by
  have hn : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) (le_trans hm (le_of_lt hmn))
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2 * n)]
    have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
    nlinarith [pi_pos, hmn']

/-- Each previously present term strictly increases from `n` to `n + 1`:
`term n m = (1/m) * ψ (mπ / 2n)` and `ψ` is strictly antitone. -/
lemma term_lt_term_succ {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    term n m < term (n + 1) m := by
  have hn : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) (le_trans hm (le_of_lt hmn))
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have harg_lt : (m : ℝ) * π / (2 * ((n + 1 : ℕ) : ℝ)) < (m : ℝ) * π / (2 * n) := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    push_cast
    linarith
  have hpsi := strictAntiOn_psi (arg_mem_Ioo hm (lt_trans hmn (Nat.lt_succ_self n)))
    (arg_mem_Ioo hm hmn) harg_lt
  have hterm : ∀ k : ℕ, (0:ℝ) < k →
      term k m = (1 / m) * psi ((m : ℝ) * π / (2 * k)) := by
    intro k hk
    rw [term, psi]
    field_simp
  rw [hterm n hn, hterm (n + 1) (by positivity)]
  exact mul_lt_mul_of_pos_left hpsi (by positivity)

/-- The new term appearing at `n + 1` is positive. -/
lemma term_succ_self_pos {n : ℕ} (hn : 2 ≤ n) : 0 < term (n + 1) n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
  have harg := arg_mem_Ioo (n := n + 1) (m := n) (by omega) (Nat.lt_succ_self n)
  rw [term]
  apply mul_pos (by positivity)
  apply div_pos
  · exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, harg.1], harg.2⟩
  · exact sin_pos_of_pos_of_lt_pi harg.1 (by linarith [pi_pos, harg.2])

/-- One step: `aₙ < aₙ₊₁` for `n ≥ 2`. -/
theorem a_lt_a_succ {n : ℕ} (hn : 2 ≤ n) : a n < a (n + 1) := by
  rw [a_eq_sum_term, a_eq_sum_term, Finset.sum_Ico_succ_top (by omega : 1 ≤ n)]
  have hsum : ∑ m ∈ Finset.Ico 1 n, term n m
      < ∑ m ∈ Finset.Ico 1 n, term (n + 1) m := by
    apply Finset.sum_lt_sum
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact le_of_lt (term_lt_term_succ hm.1 hm.2)
    · exact ⟨1, by rw [Finset.mem_Ico]; omega, term_lt_term_succ le_rfl (by omega)⟩
  have hnew := term_succ_self_pos hn
  linarith

/-- Main theorem: `aₙ = (π / 2n) * Σ_{m=1}^{n-1} cot (mπ / 2n)` is strictly
increasing for `n ≥ 2`. -/
theorem a_strictMonoOn : StrictMonoOn a (Set.Ici 2) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hxy
  clear hy hxy
  induction k with
  | zero =>
    simpa using a_lt_a_succ hx
  | succ k ih =>
    have h1 : a x < a (x + k + 1) := ih
    have h2 : a (x + k + 1) < a (x + k + 1 + 1) := a_lt_a_succ (by omega)
    have heq : x + (k + 1) + 1 = x + k + 1 + 1 := by omega
    rw [heq]
    exact lt_trans h1 h2

end ChebyshevLebesgue
