import AscentCoarseUpper
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SimultaneousPatterns

open Real

/-- Coarse logarithmic upper estimate with a single log-log saving.
It is weaker than the paper's coefficient 2 in the log-log term. -/
theorem original_count_log_coarse_upper (n : Nat)
    (hL : 4 ≤ Real.log (n : ℝ)) :
    Real.log (ascentAvoidanceCount (n+1) : ℝ) ≤
       (n : ℝ) * (Real.log n - Real.log (Real.log n) + 12) := by
  let L := Real.log (n : ℝ)
  change 4 ≤ L at hL
  change _ ≤ (n:ℝ)*(L-Real.log L+12)
  have hLpos : 0 < L := by linarith
  have hn' : 0 < n := by
    by_contra he
    have hh : n = 0 := by omega
    have heL : L = 0 := by simp [L,hh]
    linarith
  have hn : (0:ℝ) < n := by exact_mod_cast hn'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hLhalf : Real.log L ≤ L/2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < L/2 by positivity)
    rw [Real.log_div hLpos.ne' (by norm_num)] at h
    linarith
  let X := (n : ℝ)*(L-Real.log L+2)
  have hX : 0 ≤ X := by
    dsimp [X]
    exact mul_nonneg hn.le (by linarith)
  let M := ⌊Real.exp X⌋₊
  have hM r (hr : 1 ≤ r) (hrn : 2*r ≤ n) : (r+1)^(n-2*r) ≤ M := by
    let s : ℝ := (r:ℝ)+1
    let z : ℝ := s*L/n
    have hs : 0 < s := by dsimp [s]; positivity
    have hs1 : 1 ≤ s := by dsimp [s]; exact le_add_of_nonneg_left (by positivity)
    have hZ : 0 < z := by dsimp [z]; positivity
    have hnsub : ((n-2*r : Nat):ℝ) = (n:ℝ)-2*(r:ℝ) := by
      rw [Nat.cast_sub hrn]; push_cast; rfl
    have hp : 0 ≤ (n:ℝ)-2*(r:ℝ) := by rw [← hnsub]; positivity
    have hlog : Real.log s = L - Real.log L + Real.log z := by
      dsimp only [z]
      rw [Real.log_div (by positivity) hn.ne',Real.log_mul hs.ne' hLpos.ne']
      change Real.log s = L - Real.log L + (Real.log s + Real.log L - L)
      ring
    have htail : ((n:ℝ)-2*(r:ℝ))*Real.log s ≤ X := by
      by_cases hz : z ≤ 1
      · have hz' := Real.log_nonpos hZ.le hz
        have hsmall : Real.log s ≤ L-Real.log L := by linarith
        have hnon : 0 ≤ Real.log s := Real.log_nonneg hs1
        calc
          _ ≤ (n:ℝ)*Real.log s := mul_le_mul_of_nonneg_right (by linarith [show (0:ℝ) ≤ r by positivity]) hnon
          _ ≤ X := by dsimp [X]; gcongr; linarith
      · have hz' : 0 ≤ Real.log z := Real.log_nonneg (le_of_lt (lt_of_not_ge hz))
        have hmul : (n:ℝ)*z = s*L := by dsimp [z]; field_simp
        have hb : (n:ℝ)*Real.log z ≤ s*L := by
          rw [← hmul]
          gcongr
          linarith [Real.log_le_sub_one_of_pos hZ]
        have hf : (r:ℝ)*L ≤ 2*(r:ℝ)*(L-Real.log L) := by
          calc
            _ = (r:ℝ)*(2*(L/2)) := by ring
            _ ≤ (r:ℝ)*(2*(L-Real.log L)) := by gcongr; linarith
            _ = _ := by ring
        have hd : L ≤ n := by
          change Real.log (n:ℝ) ≤ n
          linarith [Real.log_le_sub_one_of_pos hn]
        have hpos : 0 ≤ (2*(r:ℝ))*Real.log z := by positivity
        rw [hlog]
        dsimp [X,s] at *
        nlinarith
    apply Nat.le_floor
    push_cast
    change s^(n-2*r) ≤ Real.exp X
    have he : s^(n-2*r) = Real.exp (((n-2*r : Nat):ℝ)*Real.log s) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [he,Real.exp_le_exp,hnsub]
    exact htail
  have hbound := original_count_coarse_upper n M hM
  have hbound' : (ascentAvoidanceCount (n+1) : ℝ) ≤ 2^(n+1)*(1+(n:ℝ)^3*M) := by
    exact_mod_cast hbound
  have ha : 0 < (ascentAvoidanceCount (n+1) : ℝ) := by
    have hh : 0 < ascentAvoidanceCount (n+1) := by
      rw [ordinaryGenerating_coefficients]
      have hp : 0 < 2^n := Nat.pow_pos (by omega)
      omega
    exact_mod_cast hh
  have hMcast : (M:ℝ) ≤ Real.exp X := Nat.floor_le (by positivity)
  have heX : (1:ℝ) ≤ Real.exp X := Real.one_le_exp_iff.mpr hX
  have hncube : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ hn1
  have hc : 1 + (n:ℝ)^3*(M:ℝ) ≤ 2*((n:ℝ)^3*Real.exp X) := by
    have hprod : (1:ℝ) ≤ (n:ℝ)^3*Real.exp X := one_le_mul_of_one_le_of_one_le hncube heX
    have hterm := mul_le_mul_of_nonneg_left hMcast (by positivity : 0 ≤ (n:ℝ)^3)
    linarith
  have hbound'' : (ascentAvoidanceCount (n+1) : ℝ) ≤ 2^(n+1)*(2*((n:ℝ)^3*Real.exp X)) := by
    exact hbound'.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have h' := Real.log_le_log ha hbound''
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow, Real.log_exp] at h'
  push_cast at h'
  change Real.log (ascentAvoidanceCount (n+1) : ℝ) ≤ 
    ((n:ℝ)+1)*Real.log 2 + (Real.log 2 + (3*L + X)) at h'
  have hnL : L ≤ n := by change Real.log (n:ℝ) ≤ n; linarith [Real.log_le_sub_one_of_pos hn]
  dsimp [X] at h'
  nlinarith

end SimultaneousPatterns

#print axioms SimultaneousPatterns.original_count_log_coarse_upper
