import AscentNormalization
import AscentPolynomialBarrier

namespace SimultaneousPatterns

open Filter Real

theorem normalized_small (A : ℝ) (hA : 1 ≤ A) (x : ℝ) (hx : 0 < x) :
    ∀ᶠ n : Nat in atTop, normalized n*A^n ≤ x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (normalized_exponential_upper A (by linarith))
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (-Real.log x))
  apply eventually_atTop.mpr
  refine ⟨max N T + 1, ?_⟩
  intro n hn
  have hnn : n-1+1 = n := by omega
  have h₁ := hN (n-1) (by omega)
  have h₂ := hT (n-1) (by omega)
  rw [hnn] at h₁
  apply h₁.trans
  rw [← Real.exp_log hx,Real.exp_le_exp]
  linarith

theorem not_PRecursive_normalized : ¬ PRecursive normalized :=
  not_PRecursive_of_decay_window normalized normalized_pos normalized_small normalized_subfactorial_lower

theorem ascent_avoidance_not_PRecursive :
    ¬ PRecursive (fun n => (ascentAvoidanceCount n : ℝ)) := by
  intro h
  exact not_PRecursive_normalized (precursive_div_factorial h)

end SimultaneousPatterns

#print axioms SimultaneousPatterns.ascent_avoidance_not_PRecursive
