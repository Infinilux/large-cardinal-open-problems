import AscentNormalization
import Mathlib.Data.Nat.Choose.Bounds

namespace SimultaneousPatterns

open Real

theorem log_choose_entropy (K B : Nat) (hB : 0 < B) :
    Real.log (Nat.choose (K+B) B : ℝ) ≤
      (B:ℝ)*(1+Real.log (((K:ℝ)+B)/B)) := by
  have hBp : (0:ℝ)<B := by exact_mod_cast hB
  have hKp : (0:ℝ)<(K:ℝ)+B := by positivity
  have hf : (0:ℝ)<(Nat.factorial B:ℝ) := by exact_mod_cast Nat.factorial_pos B
  have hc : (0:ℝ)<(Nat.choose (K+B) B:ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left ..)
  have hh := Real.log_le_log hc (Nat.choose_le_pow_div (α:=ℝ) B (K+B))
  rw [Real.log_div (by positivity) hf.ne',Real.log_pow] at hh
  push_cast at hh
  rw [Real.log_div hKp.ne' hBp.ne']
  have hf' := log_factorial_lower B hB
  nlinarith

theorem log_max_le_scaled (u : ℝ) (hu : 0 < u) :
    Real.log (max 1 u) ≤ u/16+Real.log 16 := by
  by_cases h : u ≤ 1
  · rw [max_eq_left h,Real.log_one]
    have h' := Real.log_nonneg (show (1:ℝ)≤16 by norm_num)
    linarith
  · rw [max_eq_right (by linarith)]
    have h' := Real.log_le_sub_one_of_pos (show 0 < u/16 by positivity)
    rw [Real.log_div hu.ne' (by norm_num)] at h'
    linarith

set_option maxHeartbeats 800000 in
/-- Uniform upper estimate for the only nontrivial factors left by
the lossless packet count. -/
theorem sharp_log_envelope (n r D E B : Nat) (hr : 1≤r) (hnr : 2*r≤n)
    (hD : D≤E+(r+1)) (hDEB : D+B+E ≤ n-2*r)
    (hL : 256 ≤ Real.log (n:ℝ)) (hq : (Real.log (n:ℝ))^2 ≤ n) :
    Real.log (((r+1)^D * Nat.choose ((r+1)*(D+1)+B) B : Nat):ℝ) ≤
      (n:ℝ)*(Real.log n-2*Real.log (Real.log n)+40) := by
  let L := Real.log (n:ℝ)
  let N : ℝ := n
  let R : ℝ := (r:ℝ)+1
  let d : ℝ := D
  let b : ℝ := B
  let K : Nat := (r+1)*(D+1)
  let F : ℝ := ((r+1)^D * Nat.choose (K+B) B : Nat)
  change 256 ≤ L at hL
  change L^2 ≤ N at hq
  change Real.log F ≤ N*(L-2*Real.log L+40)
  have hLp : 0 < L := by linarith
  have hNp : 0 < N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hRp : 0 < R := by dsimp [R]; positivity
  have hR : R ≤ N := by dsimp [R,N]; exact_mod_cast (show r+1≤n by omega)
  have hdp : 0 ≤ d := by dsimp [d]; positivity
  have hbp : 0 ≤ b := by dsimp [b]; positivity
  have hD1 : d+1 ≤ N := by dsimp [d,N]; exact_mod_cast (show D+1≤n by omega)
  have hBD : b+d ≤ N := by dsimp [b,d,N]; exact_mod_cast (show B+D≤n by omega)
  have hbN : b ≤ N := by linarith
  have hK : (K:ℝ) = R*(d+1) := by dsimp [K,R,d]; push_cast; rfl
  have hdefD : d ≤ N-b-d := by
    have h : d+d+b ≤ N := by dsimp [d,N,b]; exact_mod_cast (show D+D+B≤n by omega)
    linarith
  have hdefR : R ≤ N-b-d := by
    have h : R+b+d ≤ N := by dsimp [R,N,b,d]; exact_mod_cast (show r+1+B+D≤n by omega)
    linarith
  have h16 := Real.log_le_sub_one_of_pos (show (0:ℝ)<16 by norm_num)
  have h4 := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  have hlogL : Real.log L ≤ L/8 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < L/16 by positivity)
    rw [Real.log_div hLp.ne' (by norm_num)] at h
    linarith
  have hlogLp : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlogR : Real.log R ≤ L := Real.log_le_log hRp hR
  have hch : 0 < (Nat.choose (K+B) B : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left ..)
  have hlogF : Real.log F = d*Real.log R + Real.log (Nat.choose (K+B) B : ℝ) := by
    dsimp [F,d,R]
    push_cast
    rw [Real.log_mul (by positivity) hch.ne',Real.log_pow]
  by_cases hB : B = 0
  · have he : b = 0 := by simp [b,hB]
    rw [hlogF,hB,Nat.choose_zero_right,Nat.cast_one,Real.log_one,add_zero]
    have h₁ := mul_le_mul_of_nonneg_left hlogR hdp
    have h₂ : d ≤ N/2 := by linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hLp.le
    nlinarith only [h₁,h₃,mul_le_mul_of_nonneg_left hlogL hNp.le,
      mul_nonneg hNp.le hLp.le,hNp.le]
  have hBpos : 0<B := by omega
  have hbp' : 0<b := by dsimp [b]; exact_mod_cast hBpos
  let T : ℝ := ((K:ℝ)+b)/b
  have hT : 0 < T := by dsimp [T]; positivity
  have hent : Real.log F ≤ d*Real.log R + b*(1+Real.log T) := by
    rw [hlogF]
    gcongr
    exact log_choose_entropy K B hBpos
  by_cases hsmall : 3*b ≤ N
  · have hKsmall : (K:ℝ)+b ≤ 2*N^2 := by
      rw [hK]
      have hf := mul_le_mul hR hD1 (by linarith : 0≤d+1) hNp.le
      nlinarith
    have hs' : T ≤ 2*N*(N/b) := by
      dsimp [T]
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hbp
      nlinarith
    have hlT := Real.log_le_log hT hs'
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hNp.ne',
      Real.log_div hNp.ne' hbp'.ne'] at hlT
    change Real.log T ≤ Real.log 2 + L + (Real.log N - Real.log b) at hlT
    have hlogb : b*(Real.log N-Real.log b) ≤ N := by
      have htmp := Real.log_le_sub_one_of_pos (show 0 < N/b by positivity)
      rw [Real.log_div hNp.ne' hbp'.ne'] at htmp
      have hh := mul_le_mul_of_nonneg_left htmp hbp
      have hc : b*(N/b-1) = N-b := by field_simp
      rw [hc] at hh
      linarith
    have hbmul := mul_le_mul_of_nonneg_left hlT hbp
    have hdmul := mul_le_mul_of_nonneg_left hlogR hdp
    have hsum : d+b ≤ 2*N/3 := by linarith
    have hsumL := mul_le_mul_of_nonneg_right hsum hLp.le
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    have h2b := mul_le_mul_of_nonneg_left h2 hbp
    nlinarith only [hent,hlogb,hbmul,hdmul,hsumL,h2b,hbN,
      mul_le_mul_of_nonneg_left hlogL hNp.le,mul_nonneg hNp.le hLp.le,hNp.le]
  · let U := R*L/N
    let V := (d+1)*L/N
    let U' := max 1 U
    let V' := max 1 V
    have hUp : 0<U := by dsimp [U]; positivity
    have hVp : 0<V := by dsimp [V]; positivity
    have hU1 : 1≤U' := le_max_left ..
    have hV1 : 1≤V' := le_max_left ..
    have hU : U≤U' := le_max_right ..
    have hV : V≤V' := le_max_right ..
    have hNq : 1 ≤ N/L^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    have hTlarge : T ≤ 4*(N/L^2)*U'*V' := by
      have hA : (K:ℝ)/b ≤ 3*((K:ℝ)/N) := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hbp' hNp).mpr
        nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hsmall)) (by positivity : 0≤(K:ℝ))]
      have hKU : (K:ℝ)/N = (N/L^2)*U*V := by
        rw [hK]
        dsimp [U,V]
        field_simp
      have hUV := mul_le_mul hU hV hVp.le (by linarith : 0≤U')
      have hscale := mul_le_mul_of_nonneg_left hUV (by positivity : 0≤N/L^2)
      have hUV1 : 1≤U'*V' := one_le_mul_of_one_le_of_one_le hU1 hV1
      have hscale1 : 1≤(N/L^2)*(U'*V') := one_le_mul_of_one_le_of_one_le hNq hUV1
      have hTdef : T = (K:ℝ)/b+1 := by dsimp [T]; field_simp
      rw [hKU] at hA
      rw [hTdef]
      nlinarith only [hA,hscale,hscale1]
    have hlt := Real.log_le_log hT hTlarge
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_div hNp.ne' (by positivity),Real.log_pow] at hlt
    change Real.log T ≤ Real.log 4 + (L-2*Real.log L)+Real.log U'+Real.log V' at hlt
    have hlR : Real.log R = L-Real.log L+Real.log U := by
      dsimp [U]
      rw [Real.log_div (by positivity) hNp.ne',Real.log_mul hRp.ne' hLp.ne']
      change Real.log R = L-Real.log L+(Real.log R+Real.log L-L)
      ring
    have hhU := Real.log_le_log hUp hU
    have hUlog := log_max_le_scaled U hUp
    have hVlog := log_max_le_scaled V hVp
    have hUpos := Real.log_nonneg hU1
    have hVpos := Real.log_nonneg hV1
    have hUb := mul_le_mul_of_nonneg_right hBD hUpos
    have hVb := mul_le_mul_of_nonneg_right hbN hVpos
    have hUn := mul_le_mul_of_nonneg_left hUlog hNp.le
    have hVn := mul_le_mul_of_nonneg_left hVlog hNp.le
    have hUn' : N*(U/16+Real.log 16) = R*L/16+N*Real.log 16 := by
      dsimp [U]
      field_simp
    have hVn' : N*(V/16+Real.log 16) = (d+1)*L/16+N*Real.log 16 := by
      dsimp [V]
      field_simp
    rw [hUn'] at hUn
    rw [hVn'] at hVn
    have hbb := mul_le_mul_of_nonneg_left hlt hbp
    have hdd := mul_le_mul_of_nonneg_left hhU hdp
    rw [hlR] at hent
    have herr : d*Real.log L + R*L/16+(d+1)*L/16 ≤
        (N-b-d)*(L-2*Real.log L)+N := by
      have hdL := mul_le_mul_of_nonneg_left hlogL hdp
      have hz : 0≤N-b-d := by linarith
      have hprod := mul_le_mul_of_nonneg_left hlogL hz
      have hRprod := mul_le_mul_of_nonneg_right hdefR hLp.le
      have hDprod := mul_le_mul_of_nonneg_right hdefD hLp.le
      have hLN : L ≤ N := by
        change Real.log (n:ℝ) ≤ n
        linarith [Real.log_le_sub_one_of_pos hNp]
      have hpos := mul_nonneg hz hLp.le
      nlinarith only [hdL,hprod,hRprod,hDprod,hLN,hpos,hNp.le]
    have hlin1 := mul_le_mul_of_nonneg_left h4 hbp
    have hlin2 := mul_le_mul_of_nonneg_left h16 hNp.le
    nlinarith only [hent,hbb,hdd,hUb,hVb,hUn,hVn,herr,hlin1,hlin2,hbN,hNp.le]

end SimultaneousPatterns
