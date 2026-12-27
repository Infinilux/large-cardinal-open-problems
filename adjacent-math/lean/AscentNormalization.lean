import AscentLogLower
import AscentLogCoarseUpper
import Mathlib.Data.Nat.Factorial.Basic

namespace SimultaneousPatterns

open Filter Real

noncomputable def normalized (n : Nat) : ℝ :=
  (ascentAvoidanceCount n : ℝ) / (Nat.factorial n : ℝ)

theorem original_count_pos (n : Nat) : 0 < ascentAvoidanceCount n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [ordinaryGenerating_coefficients]
    have hp : 0 < 2^n := Nat.pow_pos (by omega)
    omega

theorem normalized_pos (n : Nat) : 0 < normalized n := by
  apply div_pos
  · exact_mod_cast (original_count_pos n)
  · exact_mod_cast (Nat.factorial_pos n)

theorem log_factorial_lower (n : Nat) (h : n > 0) :
    (n:ℝ)*Real.log n - n ≤ Real.log (Nat.factorial n : ℝ) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast h
  have hf : (0:ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast (Nat.factorial_pos n)
  have hpow := Real.pow_div_factorial_le_exp (n:ℝ) hpos.le n
  have hl := Real.log_le_log (by positivity : 0 < (n:ℝ)^n/(Nat.factorial n:ℝ)) hpow
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at hl
  linarith

theorem log_factorial_upper (n : Nat) (h : n > 0) :
    Real.log (Nat.factorial n : ℝ) ≤ (n:ℝ)*Real.log n := by
  have hc : (Nat.factorial n:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast (Nat.factorial_le_pow n)
  have hpos : (0:ℝ) < n := by exact_mod_cast h
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast (Nat.factorial_pos n)) hc

/-- After dividing by n!, multiplying by any fixed exponential still leaves
an eventually exponential decay. Enough here is the coarse log-log saving. -/
theorem normalized_exponential_upper (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : Nat in atTop, normalized (n+1)*A^(n+1) ≤ Real.exp (-(n:ℝ)) := by
  let L := fun n : Nat => Real.log (n:ℝ)
  have ht : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually_ge_atTop 4,
    ht'.eventually_ge_atTop (15+2*|Real.log A|),eventually_ge_atTop (1:Nat)] with n hn hnl hn1
  have hpos : 0 < n := by omega
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have H := original_count_log_coarse_upper n hn
  have hfa : (Nat.factorial n:ℝ) ≤ (Nat.factorial (n+1):ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hff := Real.log_le_log (show (0:ℝ) < (Nat.factorial n:ℝ) by exact_mod_cast (Nat.factorial_pos n)) hfa
  have hfl := log_factorial_lower n hpos
  have ha : (0:ℝ) < (ascentAvoidanceCount (n+1):ℝ) := by exact_mod_cast (original_count_pos _)
  have hf : (0:ℝ) < (Nat.factorial (n+1):ℝ) := by exact_mod_cast (Nat.factorial_pos _)
  have hnorm : 0 < normalized (n+1) := normalized_pos _
  apply (Real.log_le_log_iff (mul_pos hnorm (pow_pos hA _)) (Real.exp_pos _)).mp
  rw [Real.log_exp, Real.log_mul hnorm.ne' (by positivity), Real.log_pow,normalized,
    Real.log_div ha.ne' hf.ne']
  push_cast
  change Real.log (ascentAvoidanceCount (n+1) : ℝ) - Real.log (Nat.factorial (n+1) : ℝ)
    + ((n:ℝ)+1)*Real.log A ≤ -(n:ℝ)
  change 15+2*|Real.log A| ≤ Real.log (Real.log (n:ℝ)) at hnl
  have h1 := le_abs_self (Real.log A)
  have h2 : 0 ≤ |Real.log A| := abs_nonneg _
  have h3 : 0 ≤ ((n:ℝ)-1)*|Real.log A| := mul_nonneg (by linarith) h2
  nlinarith

/-- After dividing by n!, the lower bound precludes all fixed positive
factorial-power rates of decay. -/
theorem normalized_subfactorial_lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : Nat in atTop, Real.exp (-ε * (n:ℝ) * Real.log n) ≤ normalized n := by
  let C := 11+Real.log 8
  have hc : 0 < C := by
    dsimp [C]
    have h := Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num)
    linarith
  have hL : ∀ᶠ n : Nat in atTop, (1:ℝ) ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hs : ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε/4*x := by
    have h := (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop)
      (c:=ε/4) (by positivity)
    filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hx hy
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hy),Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ x)] at hx
    exact hx
  have hh : Filter.Tendsto (fun n : Nat => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [original_count_log_lower_eventually, hL, hh.eventually hs,
    hh.eventually_ge_atTop (2*C/ε),eventually_ge_atTop (1:Nat)] with n hlo hL' hlog hC hn
  have hn' : (0:ℝ) ≤ n := by positivity
  have hu := log_factorial_upper n (by omega)
  have hCa := (div_le_iff₀ he).mp hC
  have hh' : 2*Real.log (Real.log (n:ℝ))+C ≤ ε*Real.log (n:ℝ) := by
    dsimp [C] at hCa ⊢
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hh' hn'
  have hnorm := normalized_pos n
  apply (Real.log_le_log_iff (by positivity) hnorm).mp
  rw [Real.log_exp, normalized,Real.log_div (by exact_mod_cast (original_count_pos n).ne')
    (by exact_mod_cast (Nat.factorial_pos n).ne')]
  dsimp [C] at hmul
  nlinarith

end SimultaneousPatterns
