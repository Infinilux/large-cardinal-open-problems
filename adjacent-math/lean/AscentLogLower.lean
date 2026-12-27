import AscentLower
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SimultaneousPatterns

open Real

/-- Lower logarithmic estimate on the exact counting function, with the
paper's leading and log-log coefficients and an explicit linear error. -/
theorem original_count_log_lower (n : Nat)
    (hL : 12 ≤ Real.log (n : ℝ))
    (hq : 8 * (Real.log (n : ℝ))^2 ≤ n) :
    (n : ℝ) * (Real.log n - 2 * Real.log (Real.log n) - (11 + Real.log 8)) ≤
      Real.log (ascentAvoidanceCount n : ℝ) := by
  let L := Real.log (n : ℝ)
  change 12 ≤ L at hL
  change 8 * L^2 ≤ n at hq
  change (n : ℝ) * (L - 2 * Real.log L - (11 + Real.log 8)) ≤ _
  have hl : 0 < L := by linarith
  have hn : (0 : ℝ) < n := by nlinarith
  let B := ⌊L⌋₊
  let x : ℝ := n / (4*L^2)
  let w := ⌊x⌋₊
  let r := B*w + 2
  have hxn : 2 ≤ x := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hw₁ : (w : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hw₂ : x < (w : ℝ) + 1 := Nat.lt_floor_add_one x
  have hw₃ : x/2 ≤ (w : ℝ) := by linarith
  have hwpos : 0 < (w : ℝ) := by linarith
  have hB₁ : (B : ℝ) ≤ L := Nat.floor_le hl.le
  have hB₂ : L < (B : ℝ)+1 := Nat.lt_floor_add_one L
  have hB₃ : L/2 ≤ (B : ℝ) := by linarith
  have hnL : 8*L ≤ (n : ℝ)/L := (le_div_iff₀ hl).mpr (by nlinarith)
  have hBW : (B : ℝ)*(w : ℝ) ≤ (n : ℝ)/(4*L) := by
    calc
      _ ≤ L*x := mul_le_mul hB₁ hw₁ (by positivity) hl.le
      _ = _ := by dsimp [x]; field_simp
  have hR : (r : ℝ) ≤ (n : ℝ)/(4*L)+2 := by
    dsimp [r]
    push_cast
    linarith
  have h2r : (2:ℝ)*(r:ℝ)+1 ≤ (n:ℝ)/L := by
    have hrel : (n : ℝ)/(4*L) = (n : ℝ)/L/4 := by ring
    rw [hrel] at hR
    linarith
  have h2rn : (2:ℝ)*(r:ℝ)+1 ≤ n := by
    apply h2r.trans
    apply (div_le_iff₀ hl).mpr
    nlinarith
  have hrn : 2*r+1 ≤ n := by exact_mod_cast h2rn
  let u := n - (2*r+1)
  let t := u/(B+3)
  let p := u%(B+3)
  have hu : u + (2*r+1) = n := Nat.sub_add_cancel hrn
  have htp : (B+3)*t+p = u := Nat.div_add_mod _ _
  have htotal : 2*r+1+t*(B+3)+p = n := by
    rw [Nat.mul_comm t (B+3), Nat.add_assoc,htp, Nat.add_comm]
    exact hu
  have hrcast : (2:ℝ)*(r:ℝ)+1+(t:ℝ)*((B:ℝ)+3)+p = n := by
    exact_mod_cast htotal
  have ht_le : (t : ℝ) ≤ 2*((n : ℝ)/L) := by
    have hmul : (t:ℝ)*(L/2) ≤ (t:ℝ)*((B:ℝ)+3) := by gcongr; linarith
    have he : ((2*((n:ℝ)/L)) * L) = 2*(n:ℝ) := by field_simp
    have hf : (t:ℝ)*L ≤ (2*((n:ℝ)/L)) * L := by
      rw [he]
      nlinarith [show (0:ℝ) ≤ p by positivity,show (0:ℝ) ≤ r by positivity]
    exact (mul_le_mul_iff_right₀ hl).mp (by simpa only [mul_comm L] using hf)
  have hp : (p : ℝ) ≤ (n : ℝ)/L := by
    have hpt : p < B+3 := Nat.mod_lt _ (by omega)
    have hpp : (p : ℝ) < (B:ℝ)+3 := by exact_mod_cast hpt
    linarith
  have hbt : (n : ℝ) - (B:ℝ)*(t:ℝ) ≤ 8*((n:ℝ)/L) := by
    nlinarith [h2r,hp,ht_le]
  have hbt_nonneg : 0 ≤ (n : ℝ) - (B:ℝ)*(t:ℝ) := by
    nlinarith [show (0:ℝ) ≤ p by positivity,show (0:ℝ) ≤ r by positivity,
      show (0:ℝ) ≤ t by positivity]
  have hlw_upper : Real.log (w:ℝ) ≤ L := by
    apply Real.log_le_log hwpos
    apply hw₁.trans
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [show (1:ℝ) ≤ 4*L^2 by nlinarith]
  have hlw_lower : L - 2*Real.log L - Real.log 8 ≤ Real.log (w:ℝ) := by
    have hhalf : x/2 = (n:ℝ)/(8*L^2) := by dsimp [x]; ring
    have hlog : Real.log ((n:ℝ)/(8*L^2)) ≤ Real.log (w:ℝ) :=
      Real.log_le_log (by positivity) (hhalf ▸ hw₃)
    rw [Real.log_div hn.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow] at hlog
    change L - (Real.log 8 + 2 * Real.log L) ≤ Real.log (w:ℝ) at hlog
    linarith
  have hcount := original_count_block_lower r B w t p
    (by dsimp [r]; omega) (by dsimp [r]; omega)
  rw [htotal] at hcount
  have hcount' : ((w:ℝ)^B)^t ≤ (ascentAvoidanceCount n : ℝ) := by exact_mod_cast hcount
  have hlog := Real.log_le_log (by positivity) hcount'
  rw [Real.log_pow,Real.log_pow] at hlog
  have hmiss : ((n : ℝ) - (B:ℝ)*(t:ℝ))*Real.log (w:ℝ) ≤ 8*(n:ℝ) := by
    calc
      _ ≤ ((n : ℝ) - (B:ℝ)*(t:ℝ))*L := mul_le_mul_of_nonneg_left hlw_upper hbt_nonneg
      _ ≤ (8*((n : ℝ)/L))*L := mul_le_mul_of_nonneg_right hbt hl.le
      _ = _ := by field_simp
  have hproduct := mul_le_mul_of_nonneg_left hlw_lower hn.le
  nlinarith


open Filter in
/-- The lower half of the logarithmic asymptotic in its usual eventual form. -/
theorem original_count_log_lower_eventually :
    ∀ᶠ n : Nat in atTop,
      (n : ℝ) * (Real.log n - 2 * Real.log (Real.log n) - (11 + Real.log 8)) ≤
        Real.log (ascentAvoidanceCount n : ℝ) := by
  have hL : ∀ᶠ n : Nat in atTop, 12 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 12
  have hq : ∀ᶠ x : ℝ in atTop, 8 * (Real.log x)^2 ≤ x := by
    have h := (Asymptotics.isLittleO_iff.mp
      (Real.isLittleO_pow_log_id_atTop (n:=2))) (c:=1/8) (by norm_num)
    filter_upwards [h, eventually_ge_atTop (0:ℝ)] with x hx hn
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x)),
      Real.norm_eq_abs, abs_of_nonneg hn] at hx
    linarith
  filter_upwards [hL, tendsto_natCast_atTop_atTop.eventually hq] with n hl hquad
  exact original_count_log_lower n hl hquad

end SimultaneousPatterns

#print axioms SimultaneousPatterns.original_count_log_lower_eventually
