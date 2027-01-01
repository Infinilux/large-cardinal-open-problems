module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

@[expose] public section

open Filter Set Metric Complex
open scoped Topology BigOperators
namespace WheelDomination

/-! 轮图连通支配根的极限曲线，按照纸稿的变量替换与局部对数压缩方法。 -/
def wd_f (m : ℕ) (x : ℂ) := x * (1+x)^m + x^(m-2) * ((m:ℂ)*(1+x)+x^2)
def wd_q (m : ℕ) (w : ℂ) := w^m + (m:ℂ)*w*(w-1)^2+(w-1)

theorem wd_transform (m : ℕ) (hm : 3 ≤ m) (x : ℂ) (hx : x ≠ 0) :
    wd_f m x = 0 ↔ wd_q m ((1+x)/x) = 0 := by
  have h : x ^ m * wd_q m ((1+x)/x) = wd_f m x / x := by
    unfold wd_q wd_f
    have hh : (1+x)/x-1 = 1/x := by field_simp; ring
    rw [hh, div_pow]
    have hp : x^m = x^(m-3)*x^3 := by rw [← pow_add]; congr 1; omega
    have hp' : x^(m-2) = x^(m-3)*x := by rw [← pow_succ]; congr 1; omega
    rw [hp']
    calc
      _ = (1+x)^m + (m:ℂ)* (1+x)*x^(m-3) + x^(m-3)*x^2 := by
        rw [mul_add,mul_add,mul_div_cancel₀ _ (pow_ne_zero _ hx),hp]
        field_simp
      _ = _ := by field_simp; ring
  have h0 : wd_f m x / x = 0 ↔ wd_f m x = 0 := by simp [div_eq_zero_iff,hx]
  rw [← h0, ← h, mul_eq_zero]
  simp [pow_ne_zero _ hx]

def wd_a (t : ℂ) (w : ℂ) := -w*(w-1)^2-t*(w-1)

/-- 任意单位圆非 1 点，纸稿局部对数压缩映射给出任意大的 m 的根。 -/
theorem wd_circle (w : ℂ) (hw : ‖w‖ = 1) (h1 : w ≠ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ z, dist z w < ε ∧ wd_q m z = 0 := by
  let b := wd_a 0 w
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hb : b ≠ 0 := by simp [b,wd_a,hw0,sub_ne_zero.mpr h1]
  let a : ℂ × ℂ → ℂ := fun p => wd_a p.1 p.2 / b
  have ha : Continuous a := by unfold a wd_a; fun_prop
  have hcenter : a (0,w) = 1 := div_self hb
  have hc : ∀ᶠ p in 𝓝 ((0:ℂ),w), ‖a p-1‖ < 1/2 := by
    apply (ha.sub continuous_const).continuousAt.norm.eventually_lt continuousAt_const
    change ‖a (0,w)-1‖ < 1/2
    rw [hcenter,sub_self,norm_zero]; norm_num
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hc
  let r := min (min (δ/2) (ε/2)) 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r < δ := by dsimp [r]; have := min_le_left (min (δ/2) (ε/2)) (1:ℝ); linarith [min_le_left (δ/2) (ε/2)]
  have hrε : r < ε := by dsimp [r]; linarith [min_le_left (min (δ/2) (ε/2)) (1:ℝ), min_le_right (δ/2) (ε/2)]
  have hr1 : r ≤ 1 := min_le_right _ _
  let t : ℕ → ℂ := fun m => (m:ℂ)⁻¹
  have ht : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have htu : ∀ᶠ m : ℕ in atTop, ‖t m‖ < min δ 1 :=
    ht.norm.eventually_lt_const (by simp [hδ])
  let c : ℕ → ℂ := fun m => Complex.log ((m:ℂ)*b/w^m) / (m:ℂ)
  have hct : Tendsto c atTop (𝓝 0) := by
    have hnat : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hre : Tendsto (fun m : ℕ => (c m).re) atTop (𝓝 0) := by
      have h : Tendsto (fun m : ℕ => Real.log (m:ℝ) / (m:ℝ)) atTop (𝓝 0) :=
        (by simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hnat)
      have h' : Tendsto (fun m : ℕ => Real.log ‖b‖ / (m:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hnat
      have hh : Tendsto (fun m : ℕ => Real.log (m:ℝ)/(m:ℝ) + Real.log ‖b‖/(m:ℝ)) atTop (𝓝 0) := by simpa using h.add h'
      apply hh.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
      have hn : (m:ℝ) ≠ 0 := by positivity
      simp [c,Complex.log_re,norm_pow,hw,Real.log_mul hn (norm_ne_zero_iff.mpr hb)]
      ring
    have him : Tendsto (fun m : ℕ => (c m).im) atTop (𝓝 0) := by
      have hh : Tendsto (fun m : ℕ => Real.pi/(m:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
      refine squeeze_zero_norm' ?_ hh
      · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
        have hp : 0 < (m:ℝ) := by positivity
        rw [Real.norm_eq_abs,show (c m).im = (Complex.log ((m:ℂ)*b/w^m)).im / (m:ℝ) by simp [c],abs_div,abs_of_nonneg hp.le]
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩) hp.le
    have hR := (Complex.continuous_ofReal.tendsto 0).comp hre
    have hI := ((Complex.continuous_ofReal.tendsto 0).comp him).mul_const Complex.I
    simpa [Function.comp_def,Complex.re_add_im] using hR.add hI
  let T (m : ℕ) (z : ℂ) := w * Complex.exp (c m + Complex.log (a (t m,z)) / (m:ℂ))
  have hnear : ∀ᶠ m : ℕ in atTop, ∀ z ∈ closedBall w r, ‖a (t m,z)-1‖ < 1/2 := by
    filter_upwards [htu] with m hm z hz
    apply hδ'
    change max (dist (t m) 0) (dist z w) < δ
    rw [dist_zero_right,max_lt_iff]
    exact ⟨hm.trans_le (min_le_left _ _), (mem_closedBall.mp hz).trans_lt hrδ⟩
  have hlog : ∀ᶠ m : ℕ in atTop, ∀ z ∈ closedBall w r, ‖Complex.log (a (t m,z))‖ ≤ 1 := by
    filter_upwards [hnear] with m hm z hz
    have h := Complex.norm_log_one_add_half_le_self (z := a (t m,z)-1) (hm z hz).le
    rw [show 1+(a (t m,z)-1)=a (t m,z) by ring] at h
    linarith [hm z hz]
  -- 指数变量一致趋于零，因此 T_m 一致落入任意指定的小圆盘。
  have hunif : ∀ᶠ m : ℕ in atTop, ∀ z ∈ closedBall w r,
      ‖c m + Complex.log (a (t m,z))/(m:ℂ)‖ < min (r/3) (1/3) := by
    have hk : 0 < min (r/3) (1/3) := by positivity
    have hh : ∀ᶠ m : ℕ in atTop, ‖c m‖+(m:ℝ)⁻¹ < min (r/3) (1/3) :=
      (hct.norm.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).eventually_lt_const (by simpa only [norm_zero,zero_add] using hk)
    filter_upwards [hh,hlog,eventually_gt_atTop (0:ℕ)] with m hm hl hp z hz
    apply (norm_add_le _ _).trans_lt
    rw [norm_div (Complex.log (a (t m,z))),Complex.norm_natCast]
    calc
      _ ≤ ‖c m‖ + 1/(m:ℝ) := add_le_add_right (div_le_div_of_nonneg_right (hl z hz) (Nat.cast_nonneg m)) _
      _ < _ := by simpa [one_div] using hm
  have hmaps : ∀ᶠ m : ℕ in atTop, MapsTo (T m) (closedBall w r) (closedBall w r) := by
    filter_upwards [hunif] with m hm z hz
    rw [mem_closedBall,dist_eq_norm]
    have H := hm z hz
    let v := c m + Complex.log (a (t m,z))/(m:ℂ)
    change ‖w * Complex.exp v - w‖ ≤ r
    rw [show w * Complex.exp v - w = w*(Complex.exp v-1) by ring,norm_mul,hw,one_mul]
    exact (Complex.norm_exp_sub_one_le (H.trans_le (min_le_right _ _) |>.le.trans (by norm_num))).trans
      (by linarith [H.trans_le (min_le_left _ _)])
  -- 导数的分子一致有界，分母远离零，得到 O(1/m) 压缩。
  have hder : ∀ᶠ m : ℕ in atTop, ∀ z ∈ closedBall w r, ∃ D, HasDerivAt (T m) D z ∧ ‖D‖ ≤ 1/2 := by
    have hbig : ∀ᶠ m : ℕ in atTop, (150:ℝ)/‖b‖ ≤ (m:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [htu,hnear,hunif,hbig,eventually_gt_atTop (0:ℕ)] with m ht' hn hu hm hp z hz
    have hz2 : ‖z‖ ≤ 2 := by
      have H := norm_add_le (z-w) w
      rw [sub_add_cancel,hw] at H
      rw [mem_closedBall,dist_eq_norm] at hz
      linarith
    have hz3 : ‖z-1‖ ≤ 3 := by linarith [norm_sub_le z (1:ℂ), norm_one (α:=ℂ)]
    have ha0 : 1/2 ≤ ‖a (t m,z)‖ := by
      have H' := norm_add_le (a (t m,z)) (1-a (t m,z))
      rw [show a (t m,z)+(1-a (t m,z))=1 by ring,norm_one,norm_sub_rev] at H'
      linarith [hn z hz]
    have hsl : a (t m,z) ∈ Complex.slitPlane := by
      have H := Complex.abs_re_le_norm (a (t m,z)-1)
      rw [Complex.sub_re,Complex.one_re] at H
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [neg_abs_le ((a (t m,z)).re-1), hn z hz]))
    have ha' : HasDerivAt (fun y => a (t m,y)) (((-(z-1)^2-2*z*(z-1))-t m)/b) z := by
      unfold a wd_a
      convert ((((hasDerivAt_id z).neg.mul (((hasDerivAt_id z).sub_const 1).pow 2)).sub
        (((hasDerivAt_id z).sub_const 1).const_mul (t m))).div_const b) using 1 <;> simp [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,Pi.sub_apply,id]; ring
    let L := (a (t m,z))⁻¹ * (((-(z-1)^2-2*z*(z-1))-t m)/b)
    have hL : ‖L‖ ≤ 44/‖b‖ := by
      have H : ‖(-(z-1)^2-2*z*(z-1))-t m‖ ≤ 22 := by
        calc
          _ ≤ ‖-(z-1)^2-2*z*(z-1)‖ + ‖t m‖ := norm_sub_le _ _
          _ ≤ (‖z-1‖^2+2*‖z‖*‖z-1‖)+‖t m‖ := by
            apply add_le_add_left
            have H := norm_sub_le (-(z-1)^2) (2*z*(z-1))
            rw [norm_neg,Complex.norm_pow,norm_mul,norm_mul] at H
            simpa using H
          _ ≤ _ := by nlinarith [norm_nonneg (z-1),norm_nonneg z,ht'.trans_le (min_le_right δ 1)]
      change ‖(a (t m,z))⁻¹ * (((-(z-1)^2-2*z*(z-1))-t m)/b)‖ ≤ 44/‖b‖
      rw [norm_mul,norm_inv,norm_div (((-(z-1)^2-2*z*(z-1))-t m)) b]
      have hh : ‖a (t m,z)‖⁻¹ ≤ 2 := by simpa using one_div_le_one_div_of_le (by norm_num : 0 < (1/2:ℝ)) ha0
      calc
        _ ≤ 2*(22/‖b‖) := mul_le_mul hh (div_le_div_of_nonneg_right H (norm_nonneg b)) (by positivity) (by norm_num)
        _ = _ := by ring
    let v := c m + Complex.log (a (t m,z))/(m:ℂ)
    have hD : HasDerivAt (T m) (w*(Complex.exp v*(L/(m:ℂ)))) z := by
      simpa only [T,v,L,Function.comp_apply] using (((((Complex.hasDerivAt_log hsl).comp z ha').div_const (m:ℂ)).const_add (c m)).cexp).const_mul w
    have hv : ‖Complex.exp v‖ ≤ 1.5 := by
      rw [Complex.norm_exp]
      have hv' : v.re ≤ 1/3 := (Complex.re_le_norm v).trans ((hu z hz).trans_le (min_le_right _ _)).le
      exact (Real.exp_le_exp.mpr hv').trans (by
        have H := Real.exp_bound_div_one_sub_of_interval (x := 1/3) (by norm_num) (by norm_num)
        norm_num at H ⊢; linarith)
    refine ⟨_,hD,?_⟩
    rw [norm_mul,norm_mul,hw,one_mul,norm_div,Complex.norm_natCast]
    have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hm' : 0 < (m:ℝ) := by positivity
    calc
      _ ≤ 1.5*(44/‖b‖/(m:ℝ)) := mul_le_mul hv (div_le_div_of_nonneg_right hL hm'.le) (by positivity) (by norm_num)
      _ ≤ _ := by
        have h := (div_le_iff₀ hb').mp hm
        rw [div_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
  filter_upwards [hnear,hmaps,hder,eventually_gt_atTop (0:ℕ)] with m hn hm hd hp
  have hl : LipschitzOnWith (1/2) (T m) (closedBall w r) := by
    apply (convex_closedBall w r).lipschitzOnWith_of_nnNorm_deriv_le
    · exact fun z hz => (hd z hz).choose_spec.1.differentiableAt
    · intro z hz
      obtain ⟨D,hD,hN⟩ := hd z hz
      rw [hD.deriv]
      exact hN
  have hcw : ContractingWith (1/2) (fun z : closedBall w r => ⟨T m z,hm z.property⟩) :=
    ⟨by norm_num, hl.to_restrict⟩
  obtain ⟨z,hz,_,_⟩ := hcw.exists_fixedPoint ⟨w,mem_closedBall_self hr.le⟩ (by simp)
  have hz' : T m z = (z:ℂ) := congrArg Subtype.val hz
  refine ⟨z,(mem_closedBall.mp z.property).trans_lt hrε,?_⟩
  have hz0 : a (t m,z) ≠ 0 := by
    intro he; have H := hn z z.property; rw [he,zero_sub,norm_neg,norm_one] at H; norm_num at H
  have he : (T m z)^m = (m:ℂ)*wd_a (t m) z := by
    unfold T c
    rw [mul_pow,← Complex.exp_nat_mul]
    have hmn : (m:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hp
    rw [show (m:ℂ)*(Complex.log ((m:ℂ)*b/w^m)/(m:ℂ)+Complex.log (a (t m,z))/(m:ℂ)) =
        Complex.log ((m:ℂ)*b/w^m)+Complex.log (a (t m,z)) by field_simp]
    rw [Complex.exp_add,Complex.exp_log (div_ne_zero (mul_ne_zero hmn hb) (pow_ne_zero _ hw0)),Complex.exp_log hz0]
    dsimp [a]
    field_simp
  rw [hz'] at he
  unfold wd_q
  have hmn : (m:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hp
  dsimp [wd_a,t] at he
  rw [he]
  field_simp; ring


/-- 轮尺寸趋于无穷的有限聚点（允许重根与零根）。 -/
def wd_acc (f : ℕ → ℂ → ℂ) (x : ℂ) : Prop :=
  ∀ ε > 0, ∀ N : ℕ, ∃ m ≥ N+5, ∃ z, dist z x < ε ∧ f m z = 0

theorem wd_acc_seq {f : ℕ → ℂ → ℂ} {x : ℂ} :
    wd_acc f x ↔ ∃ m : ℕ → ℕ, ∃ z : ℕ → ℂ,
      Tendsto m atTop atTop ∧ Tendsto z atTop (𝓝 x) ∧ ∀ k, 5 ≤ m k ∧ f (m k) (z k) = 0 := by
  constructor
  · intro h
    choose m hm z hz using fun k : ℕ => h (1/((k:ℝ)+1)) (by positivity) k
    refine ⟨m,z,tendsto_atTop_mono (fun k => by change k ≤ m k; have := hm k; omega) tendsto_id,?_,fun k => ⟨by have := hm k; omega,(hz k).2⟩⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have hh : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun k : ℕ => by linarith) tendsto_natCast_atTop_atTop
    exact squeeze_zero (fun k => dist_nonneg) (fun k => (hz k).1.le) (by simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hh)
  · rintro ⟨m,z,hm,hz,h⟩ ε hε N
    have hh := (hm.eventually_ge_atTop (N+5)).and ((tendsto_iff_dist_tendsto_zero.mp hz).eventually_lt_const hε)
    obtain ⟨k,hk,hk'⟩ := hh.exists
    exact ⟨m k,hk,z k,hk',(h k).2⟩

theorem wd_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ z, dist z 0 < ε ∧ wd_q m z = 0 := by
  have h2 : Tendsto (fun m : ℕ => (2:ℝ)/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually_lt_const hε,eventually_ge_atTop (8:ℕ)] with m hm h8
  let p : ℝ → ℝ := fun u => u^m+(m:ℝ)*u*(u-1)^2+u-1
  have hp : Continuous p := by unfold p; fun_prop
  have hm' : (8:ℝ) ≤ (m:ℝ) := by exact_mod_cast h8
  have ht : 0 < (2:ℝ)/(m:ℝ) := by positivity
  have ht' : (2:ℝ)/(m:ℝ) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h0 : p 0 ≤ 0 := by simp [p,zero_pow (by omega : m ≠ 0)]
  have hpos : 0 ≤ p (2/(m:ℝ)) := by
    dsimp [p]
    rw [show (m:ℝ)*(2/(m:ℝ))=2 by field_simp]
    have hpow := pow_nonneg ht.le m
    nlinarith
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.le hp.continuousOn ⟨h0,hpos⟩
  refine ⟨u,?_,?_⟩
  · simpa [dist_eq_norm,abs_of_nonneg hu.1] using hu.2.trans_lt hm
  · change u^m+(m:ℝ)*u*(u-1)^2+u-1=0 at he
    have he' : u^m+(m:ℝ)*u*(u-1)^2+(u-1)=0 := by linarith
    unfold wd_q
    exact_mod_cast he'

/-- 变换后的根序列：单位圆外不可能，圆内只能趋于 0 或 1。 -/
theorem wd_q_limit {m : ℕ → ℕ} {z : ℕ → ℂ} {w : ℂ}
    (hm : Tendsto m atTop atTop) (hz : Tendsto z atTop (𝓝 w))
    (hq : ∀ᶠ k in atTop, wd_q (m k) (z k) = 0) : ‖w‖ = 1 ∨ w = 0 ∨ w = 1 := by
  let A : ℕ → ℂ := fun k => z k*(z k-1)^2+(z k-1)/(m k:ℂ)
  have hnat : Tendsto (fun k => (m k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hinv : Tendsto (fun k => (m k:ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp hm
  have hA : Tendsto A atTop (𝓝 (w*(w-1)^2)) := by
    simpa [A,div_eq_mul_inv] using (hz.mul ((hz.sub tendsto_const_nhds).pow 2)).add ((hz.sub tendsto_const_nhds).mul hinv)
  have he : ∀ᶠ k in atTop, ‖z k‖ ^ m k/(m k:ℝ) = ‖A k‖ := by
    filter_upwards [hq,hm.eventually_gt_atTop 0] with k hk hp
    have hmn : (m k:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have h : z k ^ m k/(m k:ℂ) = -A k := by
      dsimp [A]; apply (div_eq_iff hmn).mpr
      unfold wd_q at hk
      field_simp; linear_combination hk
    simpa [Complex.norm_pow,Complex.norm_natCast] using congrArg norm h
  have hout : ¬1 < ‖w‖ := by
    intro hw
    let r := (1+‖w‖)/2
    have hr : 1 < r := by dsimp [r]; linarith
    have hzr : ∀ᶠ k in atTop, r < ‖z k‖ := hz.norm.eventually_const_lt (by dsimp [r]; linarith)
    have hb : ∀ᶠ k in atTop, ‖A k‖ < ‖w*(w-1)^2‖+1 := hA.norm.eventually_lt_const (by linarith)
    have hsmall : Tendsto (fun k => (m k:ℝ)/r^(m k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).comp hm
    have H : ∀ᶠ k in atTop, (m k:ℝ)/r^(m k) < 1/(‖w*(w-1)^2‖+1) := hsmall.eventually_lt_const (by positivity)
    obtain ⟨k,hk,ha,hb',hm',hs⟩ := (he.and (hzr.and (hb.and ((hm.eventually_gt_atTop 0).and H)))).exists
    have hrp : 0 < r^(m k) := by positivity
    have hmp : 0 < (m k:ℝ) := by exact_mod_cast hm'
    have hpow : r^(m k) ≤ ‖z k‖^(m k) := pow_le_pow_left₀ (by positivity) ha.le _
    have h1 := (div_lt_iff₀ hrp).mp hs
    have h2 : ‖z k‖^(m k) < (‖w*(w-1)^2‖+1)*(m k:ℝ) := (div_lt_iff₀ hmp).mp (hk ▸ hb')
    have h3 : 0 < ‖w*(w-1)^2‖+1 := by positivity
    have h4 := (lt_div_iff₀ h3).mp (by simpa [div_eq_mul_inv,mul_comm] using h1 : (m k:ℝ) < r^(m k)/(‖w*(w-1)^2‖+1))
    nlinarith
  by_cases hw : ‖w‖ = 1
  · exact Or.inl hw
  have hw' : ‖w‖ < 1 := lt_of_le_of_ne (le_of_not_gt hout) hw
  have hzero : Tendsto (fun k => A k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp hnat)
    filter_upwards [he,hz.norm.eventually_lt_const hw',hm.eventually_gt_atTop 0] with k hk hz' hp
    change ‖A k‖ ≤ (m k:ℝ)⁻¹
    rw [← hk,← one_div]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz'.le) (by positivity)
  have hz0 := tendsto_nhds_unique hA hzero
  exact Or.inr (by simpa [mul_eq_zero,sub_eq_zero] using hz0)

theorem wd_acc_formula (x : ℂ) :
    wd_acc wd_f x ↔ x = 0 ∨ x = -1 ∨ x.re = -1/2 := by
  have hline (x : ℂ) (hx : x ≠ 0) : ‖(1+x)/x‖ = 1 ↔ x.re = -1/2 := by
    rw [norm_div,div_eq_iff (norm_ne_zero_iff.mpr hx),one_mul]
    constructor <;> intro h
    · have H := congrArg (fun r : ℝ => r^2) h
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at H
      simp at H; nlinarith
    · have H : ‖1+x‖^2 = ‖x‖^2 := by
        rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
        simp; nlinarith
      nlinarith [norm_nonneg (1+x),norm_nonneg x]
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    obtain ⟨m,z,hm,hz,h⟩ := wd_acc_seq.mp h
    have hw : Tendsto (fun k => (1+z k)/z k) atTop (𝓝 ((1+x)/x)) :=
      (tendsto_const_nhds.add hz).div hz hx
    have hq : ∀ᶠ k in atTop, wd_q (m k) ((1+z k)/z k) = 0 := by
      filter_upwards [hz.eventually_ne hx] with k hk
      exact (wd_transform _ (by have := (h k).1; omega) _ hk).mp (h k).2
    rcases wd_q_limit hm hw hq with H|H|H
    · exact Or.inr (Or.inr ((hline x hx).mp H))
    · exact Or.inr (Or.inl (by have := (div_eq_zero_iff.mp H).resolve_right hx; linear_combination this))
    · exfalso
      have hh := (div_eq_iff hx).mp H
      have h01 : (1:ℂ) = 0 := by linear_combination hh
      exact one_ne_zero h01
  · intro h
    by_cases hx : x = 0
    · subst x
      intro ε hε N
      exact ⟨N+5,le_rfl,0,by simpa using hε,by simp [wd_f]⟩
    let w := (1+x)/x
    have hw1 : w ≠ 1 := by
      intro H
      have hh := (div_eq_iff hx).mp H
      have : (1:ℂ) = 0 := by linear_combination hh
      exact one_ne_zero this
    have hback : 1/(w-1)=x := by dsimp [w]; field_simp; ring
    have hlocal : ∀ ε > 0, ∀ᶠ m in atTop, ∃ z, dist z w < ε ∧ wd_q m z = 0 := by
      intro ε hε
      rcases h.resolve_left hx with rfl|hl
      · simpa [w] using wd_small ε hε
      · exact wd_circle w ((hline x hx).mpr hl) hw1 ε hε
    intro ε hε N
    have hc : ContinuousAt (fun y : ℂ => (1:ℂ)/(y-1)) w :=
      continuousAt_const.div (continuous_id.continuousAt.sub continuousAt_const) (sub_ne_zero.mpr hw1)
    obtain ⟨δ,hδ,hD⟩ := Metric.eventually_nhds_iff.mp ((Metric.tendsto_nhds.mp hc) ε hε)
    have hdist : 0 < dist w 1 := dist_pos.mpr hw1
    obtain ⟨m,hm,hm'⟩ := ((hlocal (min δ (dist w 1 / 2)) (by positivity)).and (eventually_ge_atTop (N+5))).exists
    obtain ⟨v,hv,hq⟩ := hm
    have hv1 : v ≠ 1 := by
      intro h; subst v; rw [dist_comm] at hv
      linarith [hv.trans_le (min_le_right δ (dist w 1 / 2))]
    refine ⟨m,hm',1/(v-1),?_,?_⟩
    · simpa only [hback] using hD (hv.trans_le (min_le_left _ _))
    · apply (wd_transform m (by omega) _ (div_ne_zero one_ne_zero (sub_ne_zero.mpr hv1))).mpr
      convert hq using 2
      field_simp; ring

end WheelDomination
