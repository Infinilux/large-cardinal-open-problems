import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# 仿射覆盖数 §2：曲线 γ 的导数与系数恢复

形式化范围：原文 `AffineCoveringNumber.md` §2 中曲线
`γ(t) = ∑ tⁿ/n! • vₙ`（`‖vₙ‖ ≤ 1`）的导数部分，完全按原文路线：
指数级数估计给出逐项求导、导数公式 (1)、界 `‖γ⁽ᵏ⁾(a)‖ ≤ e^|a|`，
以及绝对收敛双重级数按 `j + m` 分组、二项式定理消去中间系数，
得恢复公式 (2)；由此每个 `vₖ`（`k ≥ 1`）落在正阶导数张成子空间的闭包内。

指标说明：原文序列从 `n = 1` 起，此处从 `n = 0` 起（含常数项 `v₀`），
公式 (1)(2) 对一切 `k ≥ 0` 成立，正阶导数部分与原文一致。

未做部分：`vₙ` 在单位球稠密时张成闭包为全空间的组装、
闭子群陪集与 `γ([0,1])` 交有限的主论证、§1 化约、§3 紧阿贝尔群情形。
-/

open scoped Nat ContDiff Topology

namespace Acn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : ℕ → E}

/-- 原文曲线 `γ(t) = ∑ tⁿ/n! • vₙ`。 -/
noncomputable def acn_γ (v : ℕ → E) (t : ℝ) : E := ∑' n, (t ^ n / n !) • v n

omit [CompleteSpace E] in
/-- 逐项范数界：`‖(tⁿ/n!) • x‖ ≤ |t|ⁿ/n!`（`‖x‖ ≤ 1`）。 -/
lemma acn_norm_smul_le (t : ℝ) (n : ℕ) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖(t ^ n / n !) • x‖ ≤ |t| ^ n / n ! := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  exact mul_le_of_le_one_right (by positivity) hx

/-- 指数级数估计：γ 的级数在每点绝对收敛。 -/
lemma acn_summable (hv : ∀ n, ‖v n‖ ≤ 1) (t : ℝ) : Summable fun n => (t ^ n / n !) • v n :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) fun n => acn_norm_smul_le t n (hv n)

/-- 逐项求导：`γ'(a) = ∑ aʲ/j! • v_{j+1}`，即移位序列的 γ。
在 `a` 的单位球上导数项有一致可和界 `(|a|+1)ⁿ⁻¹/(n-1)!`。 -/
lemma acn_hasDerivAt (hv : ∀ n, ‖v n‖ ≤ 1) (a : ℝ) :
    HasDerivAt (acn_γ v) (acn_γ (fun n => v (n + 1)) a) a := by
  set R := |a| + 1 with hR
  -- 导数项与一致界
  set g' : ℕ → ℝ → E := fun n t => if n = 0 then 0 else (t ^ (n - 1) / (n - 1)!) • v n
  set u : ℕ → ℝ := fun n => if n = 0 then 0 else R ^ (n - 1) / (n - 1)!
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using Real.summable_pow_div_factorial R
  have hg : ∀ (n : ℕ) (t : ℝ), HasDerivAt (fun s : ℝ => (s ^ n / n !) • v n) (g' n t) t := by
    intro n t
    cases n with
    | zero =>
      convert hasDerivAt_const t (v 0) using 1
      · funext s
        show (s ^ 0 / ((0 ! : ℕ) : ℝ)) • v 0 = v 0
        rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
      · rfl
    | succ n =>
      have h := (((hasDerivAt_id t).pow (n + 1)).div_const ((n + 1)! : ℝ)).smul_const (v (n + 1))
      convert h using 1
      · funext s
        simp [Pi.pow_apply]
      · rw [show g' (n + 1) t = (t ^ n / n !) • v (n + 1) from rfl]
        congr 1
        simp only [id_eq, Nat.add_sub_cancel, mul_one]
        rw [Nat.factorial_succ]
        push_cast
        field_simp
  have hg' : ∀ n t, t ∈ Metric.ball a 1 → ‖g' n t‖ ≤ u n := by
    intro n t ht
    have htR : |t| ≤ R := by
      have h1 : |t - a| < 1 := by
        simpa [Metric.mem_ball, Real.dist_eq] using ht
      calc |t| ≤ |a| + |t - a| := by
            have := abs_add_le (a) (t - a)
            rwa [add_sub_cancel] at this
        _ ≤ R := by linarith [h1.le]
    cases n with
    | zero => simp [g', u]
    | succ n =>
      simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, u]
      refine le_trans (acn_norm_smul_le t n (hv (n + 1))) ?_
      gcongr
  have h := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    ((convex_ball a 1).isPreconnected) (fun n y _ => hg n y) hg' (Metric.mem_ball_self one_pos)
    (acn_summable hv a) (Metric.mem_ball_self one_pos)
  -- 导数级数首项为零，移位后即移位序列的 γ
  have hsum : ∑' n, g' n a = acn_γ (fun n => v (n + 1)) a := by
    have hs : Summable fun n => g' n a :=
      Summable.of_norm_bounded hu fun n => hg' n a (Metric.mem_ball_self one_pos)
    have hshift : HasSum (fun n => g' (n + 1) a) (acn_γ (fun n => v (n + 1)) a) := by
      have hfun : (fun n => g' (n + 1) a) = fun n => (a ^ n / n !) • v (n + 1) := by
        funext n
        simp [g']
      rw [hfun]
      exact (acn_summable (v := fun n => v (n + 1)) (fun n => hv _) a).hasSum
    have hzero : HasSum (fun n => g' n a) (g' 0 a + acn_γ (fun n => v (n + 1)) a) :=
      hshift.zero_add
    have hg'0 : g' 0 a = 0 := rfl
    rw [hg'0, zero_add] at hzero
    exact (hzero.unique hs.hasSum).symm
  rw [hsum] at h
  exact h

/-- γ 可微。 -/
lemma acn_differentiable (hv : ∀ n, ‖v n‖ ≤ 1) : Differentiable ℝ (acn_γ v) :=
  fun a => (acn_hasDerivAt hv a).differentiableAt

/-- 公式 (1) 的函数版：`γ⁽ᵏ⁾` 是移位序列 `j ↦ v_{k+j}` 的 γ。 -/
lemma acn_iteratedDeriv_eq (hv : ∀ n, ‖v n‖ ≤ 1) (k : ℕ) :
    iteratedDeriv k (acn_γ v) = acn_γ (fun j => v (k + j)) := by
  induction k with
  | zero => simp only [iteratedDeriv_zero, zero_add]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext a
    have h := (acn_hasDerivAt (v := fun j => v (k + j)) (fun j => hv _) a).deriv
    rw [h]
    have hfun : (fun n => v (k + (n + 1))) = (fun j => v (k + 1 + j)) := by
      funext j
      congr 1
      omega
    exact congrArg (fun w => acn_γ w a) hfun

/-- 公式 (1)：`γ⁽ᵏ⁾(a) = ∑ aʲ/j! • v_{k+j}`。 -/
lemma acn_iteratedDeriv (hv : ∀ n, ‖v n‖ ≤ 1) (k : ℕ) (a : ℝ) :
    iteratedDeriv k (acn_γ v) a = ∑' j, (a ^ j / j !) • v (k + j) := by
  rw [acn_iteratedDeriv_eq hv k]
  rfl

/-- γ 光滑。 -/
lemma acn_contDiff (hv : ∀ n, ‖v n‖ ≤ 1) : ContDiff ℝ ∞ (acn_γ v) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
  rw [acn_iteratedDeriv_eq hv m]
  exact acn_differentiable (fun j => hv _)

/-- 原文界：`‖γ⁽ᵏ⁾(a)‖ ≤ e^|a|`。 -/
lemma acn_norm_iteratedDeriv_le (hv : ∀ n, ‖v n‖ ≤ 1) (k : ℕ) (a : ℝ) :
    ‖iteratedDeriv k (acn_γ v) a‖ ≤ Real.exp |a| := by
  rw [acn_iteratedDeriv hv k a]
  have hsumm : Summable fun j => ‖(a ^ j / j !) • v (k + j)‖ :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial |a|) fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact acn_norm_smul_le a j (hv (k + j))
  calc ‖∑' j, (a ^ j / j !) • v (k + j)‖
      ≤ ∑' j, ‖(a ^ j / j !) • v (k + j)‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' j, |a| ^ j / j ! :=
        Summable.tsum_le_tsum (fun j => acn_norm_smul_le a j (hv (k + j))) hsumm
          (Real.summable_pow_div_factorial |a|)
    _ = Real.exp |a| := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- 恢复公式 (2) 的双重级数项。 -/
private noncomputable def acn_term (a : ℝ) (k : ℕ) (p : ℕ × ℕ) : E :=
  ((-a) ^ p.1 * a ^ p.2 / (p.1 ! * p.2 !)) • v (k + p.1 + p.2)

/-- 双重级数绝对收敛：范数被 `(|a|ʲ/j!)(|a|ᵐ/m!)` 控制。 -/
private lemma acn_term_summable (hv : ∀ n, ‖v n‖ ≤ 1) (a : ℝ) (k : ℕ) : Summable (acn_term (v := v) a k) := by
  refine Summable.of_norm_bounded
    (g := fun p : ℕ × ℕ => (|a| ^ p.1 / p.1 !) * (|a| ^ p.2 / p.2 !))
    (summable_mul_of_summable_norm (f := fun n => |a| ^ n / n !)
      (g := fun n => |a| ^ n / n !)
      (by simpa only [Real.norm_eq_abs, abs_div, abs_pow, abs_abs, Nat.abs_cast]
        using Real.summable_pow_div_factorial |a|)
      (by simpa only [Real.norm_eq_abs, abs_div, abs_pow, abs_abs, Nat.abs_cast]
        using Real.summable_pow_div_factorial |a|)) fun p => ?_
  obtain ⟨j, m⟩ := p
  have h1 : ‖acn_term (v := v) a k (j, m)‖
      = (|a| ^ j / j !) * (|a| ^ m / m !) * ‖v (k + j + m)‖ := by
    simp only [acn_term, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg,
      Nat.abs_cast]
    ring
  rw [h1]
  exact mul_le_of_le_one_right (by positivity) (hv _)

/-- 双重级数按 `j` 先求和：内层即 `((-a)ʲ/j!) • γ⁽ᵏ⁺ʲ⁾(a)`。 -/
private lemma acn_term_tsum_fst (hv : ∀ n, ‖v n‖ ≤ 1) (a : ℝ) (k : ℕ) :
    ∑' p, acn_term (v := v) a k p
      = ∑' j, ((-a) ^ j / j !) • iteratedDeriv (k + j) (acn_γ v) a := by
  rw [(acn_term_summable hv a k).tsum_prod]
  refine tsum_congr fun j => ?_
  rw [acn_iteratedDeriv hv (k + j) a,
    ← Summable.tsum_const_smul _ (acn_summable (v := fun m => v (k + j + m))
      (fun m => hv _) a)]
  refine tsum_congr fun m => ?_
  simp only [acn_term]
  rw [smul_smul]
  congr 1
  ring

omit [CompleteSpace E] in
/-- 纤维 `j + m = n` 上的有限和：二项式定理消去，`n ≥ 1` 时为零。 -/
private lemma acn_term_fiber (a : ℝ) (k n : ℕ) :
    ∑' p : (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {n}, acn_term (v := v) a k p
      = if n = 0 then v k else 0 := by
  -- 纤维与 `Fin (n+1)` 等价：`j ↦ (j, n - j)`
  set e : Fin (n + 1) ≃ (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {n} :=
    { toFun := fun j => ⟨(j.1, n - j.1), by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        omega⟩
      invFun := fun p => ⟨p.1.1, by
        have h := p.2
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at h
        omega⟩
      left_inv := fun j => Fin.ext rfl
      right_inv := fun ⟨⟨j, m⟩, hp⟩ => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
        apply Subtype.ext
        show (j, n - j) = (j, m)
        congr 1
        omega }
  rw [← Equiv.tsum_eq e, tsum_fintype]
  -- 提出公共因子 `v (k + n)`
  have hfac : ∀ j : Fin (n + 1),
      acn_term (v := v) a k (e j)
        = (((-a) ^ j.1 * a ^ (n - j.1) / (j.1 ! * (n - j.1)!)) : ℝ) • v (k + n) := by
    intro j
    simp only [acn_term, e, Equiv.coe_fn_mk]
    congr 2
    have hj : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
    omega
  rw [Finset.sum_congr rfl fun j _ => hfac j, ← Finset.sum_smul]
  -- 系数和 `= (1/n!) (a - a)ⁿ`
  have hcoeff : ∑ j : Fin (n + 1), (-a) ^ j.1 * a ^ (n - j.1) / (j.1 ! * (n - j.1)!)
      = if n = 0 then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j => (-a) ^ j * a ^ (n - j) / (j ! * (n - j)!)) (n + 1)]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (-a) ^ j * a ^ (n - j) / (j ! * (n - j)!)
          = (1 / n !) * (n.choose j * (-a) ^ j * a ^ (n - j)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h := Nat.choose_mul_factorial_mul_factorial hj'
      have h1 : (j ! : ℝ) ≠ 0 := by positivity
      have h2 : ((n - j)! : ℝ) ≠ 0 := by positivity
      have h3 : (n ! : ℝ) ≠ 0 := by positivity
      have h' : (n.choose j : ℝ) = n ! / (j ! * (n - j)!) := by
        rw [eq_div_iff (mul_ne_zero h1 h2)]
        have h'' : (n.choose j : ℝ) * j ! * (n - j)! = n ! := by exact_mod_cast h
        linarith [h'']
      rw [h']
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ j ∈ Finset.range (n + 1), n.choose j * (-a) ^ j * a ^ (n - j)
        = (-a + a) ^ n := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hbin]
    cases n with
    | zero => simp
    | succ n => simp
  rw [hcoeff]
  by_cases hn : n = 0 <;> simp [hn]

/-- 恢复公式 (2)：`vₖ = ∑ (-a)ʲ/j! • γ⁽ᵏ⁺ʲ⁾(a)`。
双重级数两种求和次序：按 `j` 得右端，按 `j + m` 分组得 `vₖ`。 -/
lemma acn_recover (hv : ∀ n, ‖v n‖ ≤ 1) (k : ℕ) (a : ℝ) :
    v k = ∑' j, ((-a) ^ j / j !) • iteratedDeriv (k + j) (acn_γ v) a := by
  have h1 := acn_term_tsum_fst hv a k
  have h2 : HasSum (fun n => if n = 0 then v k else 0)
      (∑' p, acn_term (v := v) a k p) := by
    have h := (acn_term_summable hv a k).hasSum.tsum_fiberwise
      (fun p : ℕ × ℕ => p.1 + p.2)
    simpa only [acn_term_fiber a k] using h
  have h3 : HasSum (fun n => if n = 0 then v k else 0) (v k) := hasSum_ite_eq 0 (v k)
  rw [← h1, h2.unique h3]

/-- 原文推论：`k ≥ 1` 时 `vₖ` 在 `a` 处正阶导数张成子空间的闭包内
（恢复级数的部分和都在张成内，极限为 `vₖ`）。 -/
lemma acn_v_mem_closure_span (hv : ∀ n, ‖v n‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    v k ∈ closure
      ((Submodule.span ℝ {y | ∃ m ≥ 1, iteratedDeriv m (acn_γ v) a = y} : Submodule ℝ E)
        : Set E) := by
  have hs : Summable fun j => ((-a) ^ j / j !) • iteratedDeriv (k + j) (acn_γ v) a := by
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial |a|).mul_right (Real.exp |a|)) fun j => ?_
    calc ‖((-a) ^ j / j !) • iteratedDeriv (k + j) (acn_γ v) a‖
        = (|a| ^ j / j !) * ‖iteratedDeriv (k + j) (acn_γ v) a‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast]
      _ ≤ (|a| ^ j / j !) * Real.exp |a| :=
          mul_le_mul_of_nonneg_left (acn_norm_iteratedDeriv_le hv (k + j) a) (by positivity)
  have htend : Filter.Tendsto
      (fun N => ∑ j ∈ Finset.range N, ((-a) ^ j / j !) • iteratedDeriv (k + j) (acn_γ v) a)
      Filter.atTop (𝓝 (v k)) := by
    have h := hs.hasSum.tendsto_sum_nat
    rwa [← acn_recover hv k a] at h
  refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + j, by omega, rfl⟩)

end Acn
