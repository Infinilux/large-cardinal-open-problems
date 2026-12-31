/-
形式化范围：原文 §2 的关键代数步——「次数 < m 的多项式序列在全体整数上
有界则为常数」，由此比较 N = 0 与 N = 1。次数 < m 以 m 阶前向差分为零
编码，有界以存在 M 使处处 ‖u x‖ ≤ M 编码；结论推广到实赋范空间值序列
（原文为实值，证明只用范数估计，取最弱强度）。
证明路线：步长 N 的差分算子分解为「求和算子 ∘ 单位差分」，故步长 N 的
k 阶差分等于求和算子 k 次作用于 k 阶单位差分；最高阶差分为常数 c 时
它等于 N^k • c，而有界性给出范数至多 2^k M，k ≥ 1 时迫使 c = 0，
逐阶降次归纳。
未做：§1 稠密陪集上的连续延拓、§2 分解本身与广义多项式延拓到 R、
§3 Whitney 逼近与混合差分界、§4 术语区分。
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

namespace Fs

variable {E : Type*} [NormedAddCommGroup E]

/-- 单位前向差分算子。 -/
def fs_d (u : ℤ → E) : ℤ → E := fun x => u (x + 1) - u x

/-- 求和算子：连续 N 个平移之和。 -/
def fs_t (N : ℕ) (u : ℤ → E) : ℤ → E := fun x => ∑ i ∈ Finset.range N, u (x + i)

/-- 步长 N 的前向差分算子。 -/
def fs_s (N : ℕ) (u : ℤ → E) : ℤ → E := fun x => u (x + N) - u x

/-- 步长 N 差分是单位差分在连续 N 点的望远镜和。 -/
theorem fs_s_apply (N : ℕ) (u : ℤ → E) (x : ℤ) :
    fs_s N u x = ∑ i ∈ Finset.range N, fs_d u (x + i) := by
  induction N with
  | zero => simp [fs_s]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [fs_s, fs_d]
    have h : x + ((N + 1 : ℕ) : ℤ) = (x + N) + 1 := by push_cast; ring
    rw [h]; abel

/-- 步长 N 差分算子 = 求和算子 ∘ 单位差分。 -/
theorem fs_s_eq (N : ℕ) (u : ℤ → E) : fs_s N u = fs_t N (fs_d u) :=
  funext fun x => fs_s_apply N u x

/-- 单位差分与求和算子交换。 -/
theorem fs_d_t (N : ℕ) (u : ℤ → E) : fs_d (fs_t N u) = fs_t N (fs_d u) := by
  funext x
  simp only [fs_d, fs_t, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : x + 1 + (i : ℤ) = x + i + 1 := by ring
  rw [h]

/-- 单位差分与求和算子的迭代交换。 -/
theorem fs_d_t_iter (N k : ℕ) (u : ℤ → E) :
    fs_d ((fs_t N)^[k] u) = (fs_t N)^[k] (fs_d u) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fs_d_t, ih]

/-- 步长 N 的 k 阶差分 = 求和算子 k 次作用于 k 阶单位差分。 -/
theorem fs_s_iter (N k : ℕ) (u : ℤ → E) :
    (fs_s N)^[k] u = (fs_t N)^[k] (fs_d^[k] u) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', fs_s_eq, ih, fs_d_t_iter,
      ← Function.iterate_succ_apply' fs_d k u,
      ← Function.iterate_succ_apply' (fs_t N) k (fs_d^[k + 1] u)]

/-- 求和算子迭代作用于常数序列：每步乘以 N。 -/
theorem fs_t_iter_const (N : ℕ) : ∀ (k : ℕ) {v : ℤ → E} {c : E},
    (∀ x, v x = c) → ∀ x, (fs_t N)^[k] v x = (N ^ k) • c := by
  intro k
  induction k with
  | zero => intro v c hv x; simpa using hv x
  | succ k ih =>
    intro v c hv x
    rw [Function.iterate_succ_apply']
    simp only [fs_t, ih hv, Finset.sum_const, Finset.card_range, ← mul_smul, pow_succ']

/-- 有界序列的步长 N 的 k 阶差分范数至多 2^k M。 -/
theorem fs_s_iter_norm_le (N : ℕ) {M : ℝ} : ∀ (k : ℕ) {u : ℤ → E},
    (∀ x, ‖u x‖ ≤ M) → ∀ x, ‖(fs_s N)^[k] u x‖ ≤ 2 ^ k * M := by
  intro k
  induction k with
  | zero => intro u hu x; simpa using hu x
  | succ k ih =>
    intro u hu x
    rw [Function.iterate_succ_apply']
    have h₁ := ih hu (x + N)
    have h₂ := ih hu x
    simp only [fs_s]
    calc ‖(fs_s N)^[k] u (x + N) - (fs_s N)^[k] u x‖
        ≤ ‖(fs_s N)^[k] u (x + N)‖ + ‖(fs_s N)^[k] u x‖ := norm_sub_le _ _
      _ ≤ 2 ^ k * M + 2 ^ k * M := add_le_add h₁ h₂
      _ = 2 ^ (k + 1) * M := by ring

/-- 单位差分为零的序列是常数。 -/
theorem fs_const_of_d_eq_zero {v : ℤ → E} (hv : fs_d v = 0) (x : ℤ) : v x = v 0 := by
  have hstep : ∀ y, v (y + 1) = v y := by
    intro y
    have h := congrFun hv y
    simp only [fs_d, Pi.zero_apply, sub_eq_zero] at h
    exact h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg x
  · induction n with
    | zero => simp
    | succ n ih =>
      have h := hstep (n : ℤ)
      push_cast
      rw [h, ih]
  · induction n with
    | zero => simp
    | succ n ih =>
      have h := hstep (-((n : ℤ) + 1))
      rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring] at h
      push_cast
      rw [← h, ih]

/-- 主定理（原文 §2）：m ≥ 1 阶差分为零（次数 < m）且在全体整数上有界
的序列是常数。 -/
theorem fs_const_of_bounded [NormedSpace ℝ E] {M : ℝ} {u : ℤ → E} (hu : ∀ x, ‖u x‖ ≤ M) :
    ∀ (m : ℕ), 1 ≤ m → fs_d^[m] u = 0 → ∀ x, u x = u 0 := by
  intro m
  induction m with
  | zero => intro h; norm_num at h
  | succ m ih =>
    intro hm hd x
    by_cases hm0 : m = 0
    · subst hm0
      exact fs_const_of_d_eq_zero (by simpa using hd) x
    · -- m ≥ 1：m 阶差分是常数 c，先迫使 c = 0 再降次
      have hv : fs_d (fs_d^[m] u) = 0 := by
        rwa [Function.iterate_succ_apply'] at hd
      set c := fs_d^[m] u 0 with hc
      have hconst : ∀ y, fs_d^[m] u y = c := fun y => fs_const_of_d_eq_zero hv y
      have key : ∀ N : ℕ, ‖(N ^ m : ℕ) • c‖ ≤ 2 ^ m * M := by
        intro N
        have h₁ : (fs_s N)^[m] u 0 = (N ^ m) • c := by
          rw [fs_s_iter, fs_t_iter_const N m hconst]
        rw [← h₁]
        exact fs_s_iter_norm_le N m hu 0
      have hc0 : c = 0 := by
        by_contra hcne
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hcne
        obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 ^ m * M / ‖c‖))
        have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
        have hNr : 2 ^ m * M / ‖c‖ < N := lt_of_le_of_lt (le_max_right _ _) hN
        have hnorm : ‖(N ^ m : ℕ) • c‖ = (N : ℝ) ^ m * ‖c‖ := by
          rw [RCLike.norm_nsmul (K := ℝ)]
          simp [nsmul_eq_mul, Nat.cast_pow]
        have hle := key N
        rw [hnorm] at hle
        have hpow : (N : ℝ) ≤ (N : ℝ) ^ m := by
          conv_lhs => rw [← pow_one (N : ℝ)]
          exact pow_le_pow_right₀ (le_of_lt hN1) (by omega)
        have hlt : 2 ^ m * M < N * ‖c‖ := by
          rwa [div_lt_iff₀ hcpos] at hNr
        have hmul : (N : ℝ) * ‖c‖ ≤ (N : ℝ) ^ m * ‖c‖ :=
          mul_le_mul_of_nonneg_right hpow (le_of_lt hcpos)
        linarith
      have hv0 : fs_d^[m] u = 0 := by
        funext y
        rw [hconst y, hc0]
        rfl
      exact ih (by omega) hv0 x

/-- 原文比较 N = 0 与 N = 1 的一步。 -/
theorem fs_eq_zero_one [NormedSpace ℝ E] {M : ℝ} {u : ℤ → E} (hu : ∀ x, ‖u x‖ ≤ M)
    {m : ℕ} (hm : 1 ≤ m) (hd : fs_d^[m] u = 0) : u 0 = u 1 :=
  (fs_const_of_bounded hu m hm hd 1).symm

end Fs
