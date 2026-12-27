import AscentPacketCard
import AscentSharpEnvelope

namespace SimultaneousPatterns

open Filter Real

theorem sharp_upper_succ (n : Nat) (hL : 256 ≤ Real.log (n:ℝ))
    (hq : (Real.log (n:ℝ))^2 ≤ n) :
    Real.log (ascentAvoidanceCount (n+1) : ℝ) ≤
      (n:ℝ)*(Real.log n-2*Real.log (Real.log n)+52) := by
  let L := Real.log (n:ℝ)
  change 256 ≤ L at hL
  change L^2 ≤ n at hq
  change _ ≤ (n:ℝ)*(L-2*Real.log L+52)
  have hLp : 0 < L := by linarith
  have hn : 0<n := by
    by_contra hh
    have he : n=0 := by omega
    simp [L,he] at hL
    linarith
  have hnp : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have h16 := Real.log_le_sub_one_of_pos (show (0:ℝ)<16 by norm_num)
  have hlogL : Real.log L ≤ L/8 := by
    have h := Real.log_le_sub_one_of_pos (show 0<L/16 by positivity)
    rw [Real.log_div hLp.ne' (by norm_num)] at h
    linarith
  let X := (n:ℝ)*(L-2*Real.log L+40)
  have hX : 0 ≤ X := mul_nonneg hnp.le (by linarith)
  let M := ⌊Real.exp X⌋₊
  have hM r (hr : 1≤r) (hrn : 2*r≤n) D E B
      (hD : D≤E+(r+1)) (hDEB : D+B+E ≤ n-2*r) :
      (r+1)^D * Nat.choose ((r+1)*(D+1)+B) B ≤ M := by
    have hh := sharp_log_envelope n r D E B hr hrn hD hDEB hL hq
    apply Nat.le_floor
    have hp : 0 < (((r+1)^D * Nat.choose ((r+1)*(D+1)+B) B : Nat):ℝ) := by
      push_cast
      have hc : 0 < (Nat.choose ((r+1)*(D+1)+B) B:ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left ..)
      positivity
    exact (Real.log_le_log_iff hp (Real.exp_pos X)).mp (by simpa only [Real.log_exp] using hh)
  have ha := original_sharp_code_upper n M hM
  have hcast : (ascentAvoidanceCount (n+1):ℝ) ≤ 2^(5*n)*(1+(n:ℝ)^3*(M:ℝ)) := by
    exact_mod_cast ha
  have hh : (M:ℝ) ≤ Real.exp X := Nat.floor_le (by positivity)
  have h1 : (1:ℝ) ≤ (n:ℝ)^3*Real.exp X :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) (Real.one_le_exp_iff.mpr hX)
  have hbound : (ascentAvoidanceCount (n+1):ℝ) ≤ 2^(5*n)*(2*((n:ℝ)^3*Real.exp X)) := by
    apply hcast.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hb := mul_le_mul_of_nonneg_left hh (by positivity : 0≤(n:ℝ)^3)
    linarith
  have hp : 0 < (ascentAvoidanceCount (n+1):ℝ) := by exact_mod_cast original_count_pos (n+1)
  have hf := Real.log_le_log hp hbound
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_exp] at hf
  push_cast at hf
  have hnL : L ≤ n := Real.log_le_sub_one_of_pos hnp |>.trans (by linarith)
  change Real.log (ascentAvoidanceCount (n+1):ℝ) ≤
    (5*(n:ℝ))*Real.log 2 + (Real.log 2+(3*L+X)) at hf
  dsimp [X] at hf
  nlinarith [mul_le_mul_of_nonneg_left h2 hnp.le]

theorem sharp_upper_eventually :
    ∀ᶠ n : Nat in atTop, Real.log (ascentAvoidanceCount n : ℝ) ≤
      (n:ℝ)*(Real.log n-2*Real.log (Real.log n)+52) := by
  have hL : ∀ᶠ n : Nat in atTop, 256 ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 256
  have hq : ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 ≤ x := by
    have h := (Asymptotics.isLittleO_iff.mp
      (Real.isLittleO_pow_log_id_atTop (n:=2))) (c:=1) (by norm_num)
    filter_upwards [h,eventually_ge_atTop (0:ℝ)] with x hh hx
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log x)),
      abs_of_nonneg hx,one_mul] using hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hL.and (tendsto_natCast_atTop_atTop.eventually hq))
  apply eventually_atTop.mpr
  refine ⟨N+1,?_⟩
  intro m hm
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨hL,hq⟩ := hN n (by omega)
    have hp : 0<n := by
      by_contra hh
      have he : n=0 := by omega
      simp [he] at hL
      linarith
    have hnp : (0:ℝ)<n := by exact_mod_cast hp
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    let L := Real.log (n:ℝ)
    let R := Real.log (n+1:ℝ)
    have hLpos : 0<L := by dsimp [L]; linarith
    have hLR : L≤R := Real.log_le_log hnp (by linarith)
    have hRpos : 0<R := hLpos.trans_le hLR
    have hlog : Real.log R-Real.log L ≤ (R-L)/L := by
      have hh := Real.log_le_sub_one_of_pos (show 0 < R/L by positivity)
      rw [Real.log_div hRpos.ne' hLpos.ne'] at hh
      have he : R/L-1 = (R-L)/L := by field_simp
      simpa only [he] using hh
    have hδ : (R-L)/L ≤ (R-L)/2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by dsimp [L]; linarith)
    have hL' : L-2*Real.log L ≤ R-2*Real.log R := by linarith
    have hRLnonneg : 0 ≤ R-2*Real.log R+52 := by
      have h := Real.log_le_sub_one_of_pos (show 0<R/4 by positivity)
      have h4 := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
      rw [Real.log_div hRpos.ne' (by norm_num)] at h
      linarith
    rw [Nat.cast_succ]
    change Real.log (ascentAvoidanceCount (n+1):ℝ) ≤ ((n:ℝ)+1)*(R-2*Real.log R+52)
    calc
      _ ≤ (n:ℝ)*(L-2*Real.log L+52) := sharp_upper_succ n hL hq
      _ ≤ (n:ℝ)*(R-2*Real.log R+52) := mul_le_mul_of_nonneg_left (by linarith) hnp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hRLnonneg

/-- The complete paper-style logarithmic asymptotic with two-sided
explicit linear error; the non-P-recursiveness endpoint is independent. -/
theorem original_count_sharp_log_asymptotic :
    ∀ᶠ n : Nat in atTop,
      |Real.log (ascentAvoidanceCount n : ℝ) -
        ((n:ℝ)*Real.log n-2*(n:ℝ)*Real.log (Real.log n))| ≤ 52*(n:ℝ) := by
  filter_upwards [sharp_upper_eventually, original_count_log_lower_eventually] with n hu hl
  have h8 := Real.log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)
  have hc := mul_le_mul_of_nonneg_left h8 (by positivity : 0≤(n:ℝ))
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

open Asymptotics in
theorem original_count_sharp_log_bigO :
    (fun n : Nat => Real.log (ascentAvoidanceCount n : ℝ) -
      ((n:ℝ)*Real.log n - 2*(n:ℝ)*Real.log (Real.log n))) =O[atTop]
        (fun n : Nat => (n:ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (c := 52)
  filter_upwards [original_count_sharp_log_asymptotic] with n hn
  simpa only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤n by positivity)] using hn

end SimultaneousPatterns

#print axioms SimultaneousPatterns.original_count_sharp_log_asymptotic
