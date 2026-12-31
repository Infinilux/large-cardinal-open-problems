import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Order.Group.Lattice
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# 三色比例 mask 引理

形式化范围：原文 `ThreeColourRatioDisjointization.md` §2 的 mask 构造本身。
原文在赋范格 `F` 中取
`d_{i,n} = p_i ∧ 2(p_i - 2^{n-1} u_i)^+ ∧ (2^{n+2} u_i - p_i)^+`，
断言其为正、`≤ p_i`、`≤ 2^{n+2} u_i`，且同色族
`D_c = {d_{i,n} : n ≡ c (mod 3)}` 两两不交（同 `i` 时靠正负部不交，
异 `i` 时靠 `u_i` 所在带不交）。这里在最弱的抽象框架——加法格序群
（ℓ-群）——中证明这些断言：只需格运算、加法与自然数倍，不用范数、
完备性与带投影。指标平移 `k = n - 1` 后只出现自然数倍，
`d_k = p ⊓ 2•(p - 2^k•u)⁺ ⊓ (2^{k+3}•u - p)⁺`。
另证原文 §2 中「在带 `2^{k+1}u ≤ p ≤ 2^{k+2}u` 上 `d_k = p`」的
纯格版本，以及 §3 用到的有限并界（有限个 mask 的并 `≤` 相应 `p_i` 的并）。

未做：§1 极大不交族的选取、§2 中 `sup_n d_{i,n} = Π_i p_i`
（需万有完备化中的带投影与 Archimedean 极限）、§3 的支配论证与主定理。
-/

variable {E : Type*} [AddCommGroup E] [Lattice E] [AddLeftMono E]

/-- 比例 mask：原文 `d_{i,n}` 在指标平移 `k = n - 1` 后的形式。 -/
def tcm_mask (p u : E) (k : ℕ) : E :=
  p ⊓ (2 • (p - 2 ^ k • u)⁺) ⊓ (2 ^ (k + 3) • u - p)⁺

/-- 基本恒等式：`a - (a ⊓ b) = (a - b)⁺`。 -/
lemma tcm_sub_inf (a b : E) : a - (a ⊓ b) = (a - b)⁺ := by
  rw [posPart_def, sub_eq_add_neg, neg_inf, add_sup]
  simp only [add_neg_cancel, sub_eq_add_neg]
  exact sup_comm _ _

/-- 截断恒等式：`x ≥ 0` 时 `(a + x) ⊓ b = (a ⊓ b) + (x ⊓ (b - a)⁺)`。
这是下文缩放不交性的引擎。 -/
lemma tcm_add_inf_eq {a b x : E} (hx : 0 ≤ x) :
    (a + x) ⊓ b = (a ⊓ b) + (x ⊓ (b - a)⁺) := by
  apply le_antisymm
  · -- 左边 `= a + (x ⊓ (b - a))`，再用 `a = (a ⊓ b) + (a - b)⁺` 拆开
    have h1 : (a + x) ⊓ b = a + (x ⊓ (b - a)) := by
      rw [add_inf]; congr 1; abel
    have h2 : a = (a ⊓ b) + (a - b)⁺ := by rw [← tcm_sub_inf]; abel
    have h2' := congrArg (fun z => z + (x ⊓ (b - a))) h2
    rw [h1, h2', add_assoc]
    apply add_le_add_right
    -- `(a - b)⁺ + (x ⊓ (b - a)) ≤ x ⊓ (b - a)⁺`
    apply le_inf
    · have h3 : (a - b)⁺ ≤ x - (x ⊓ (b - a)) := by
        rw [tcm_sub_inf]
        apply posPart_mono
        calc a - b = (a - b) + 0 := (add_zero _).symm
          _ ≤ (a - b) + x := add_le_add_right hx _
          _ = x - (b - a) := by abel
      exact le_sub_iff_add_le.mp h3
    · calc (a - b)⁺ + (x ⊓ (b - a))
          = ((a - b)⁺ + x) ⊓ ((a - b)⁺ + (b - a)) := by rw [add_inf]
        _ ≤ (a - b)⁺ + (b - a) := inf_le_right
        _ = (b - a)⁺ := by
            rw [posPart_def, posPart_def, sup_add]
            simp only [sub_add_sub_cancel, sub_self, zero_add]
            exact sup_comm _ _
  · apply le_inf
    · exact add_le_add inf_le_left inf_le_left
    · have h4 : x ⊓ (b - a)⁺ ≤ b - (a ⊓ b) := by
        rw [inf_comm a b, tcm_sub_inf]; exact inf_le_right
      calc (a ⊓ b) + (x ⊓ (b - a)⁺)
          ≤ (a ⊓ b) + (b - (a ⊓ b)) := add_le_add_right h4 _
        _ = b := add_sub_cancel _ _

/-- 缩放保持不交性：正元 `x, y` 不交则 `(m • x) ⊓ y = 0`。 -/
lemma tcm_nsmul_inf_eq_zero {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ⊓ y = 0) (m : ℕ) : (m • x) ⊓ y = 0 := by
  induction m with
  | zero => simp [hy]
  | succ m ih =>
    rw [succ_nsmul, tcm_add_inf_eq hx, ih, zero_add]
    apply le_antisymm _ (le_inf hx (posPart_nonneg _))
    calc x ⊓ (y - m • x)⁺ ≤ x ⊓ y :=
          inf_le_inf_left _ (by
            rw [posPart_def]
            exact sup_le (sub_le_self y (nsmul_nonneg hx m)) hy)
      _ = 0 := h

/-- 双边缩放保持不交性。 -/
lemma tcm_nsmul_inf_nsmul_eq_zero {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ⊓ y = 0) (m n : ℕ) : (m • x) ⊓ (n • y) = 0 := by
  rw [inf_comm]
  exact tcm_nsmul_inf_eq_zero hy (nsmul_nonneg hx _) (by
    rw [inf_comm]; exact tcm_nsmul_inf_eq_zero hx hy h m) n

/-- mask 为正（原文：`d_{i,n}` 为正）。 -/
lemma tcm_mask_nonneg {p u : E} (hp : 0 ≤ p) (k : ℕ) :
    0 ≤ tcm_mask p u k :=
  le_inf (le_inf hp (nsmul_nonneg (posPart_nonneg _) _)) (posPart_nonneg _)

omit [AddLeftMono E] in
/-- mask 不超过 `p`（原文：`d_{i,n} ≤ p_i`）。 -/
lemma tcm_mask_le_p (p u : E) (k : ℕ) : tcm_mask p u k ≤ p :=
  inf_le_left.trans inf_le_left

/-- mask 不超过 `2^{k+3} • u`（原文：`d_{i,n} ≤ 2^{n+2} u_i`）。 -/
lemma tcm_mask_le_pow {p u : E} (hp : 0 ≤ p) (hu : 0 ≤ u) (k : ℕ) :
    tcm_mask p u k ≤ 2 ^ (k + 3) • u :=
  inf_le_right.trans (by
    rw [posPart_def]
    exact sup_le (sub_le_self _ hp) (nsmul_nonneg hu _))

/-- 同一 `i`、指标差至少 3 时 mask 不交：靠同一差的正负部不交。 -/
lemma tcm_mask_inf_eq_zero_of_le {p u : E} (hp : 0 ≤ p) (hu : 0 ≤ u)
    {k k' : ℕ} (h : k + 3 ≤ k') :
    tcm_mask p u k ⊓ tcm_mask p u k' = 0 := by
  set t : E := 2 ^ (k + 3) • u with ht
  have h1 : tcm_mask p u k ≤ (p - t)⁻ := by
    refine inf_le_right.trans_eq ?_
    rw [negPart_def, posPart_def]; congr 1; abel
  have h2 : tcm_mask p u k' ≤ 2 • (p - t)⁺ := by
    refine (inf_le_left.trans inf_le_right).trans ?_
    apply nsmul_le_nsmul_right
    apply posPart_mono
    have hpow : (2:ℕ) ^ (k + 3) ≤ 2 ^ k' :=
      Nat.pow_le_pow_right (by norm_num) h
    exact sub_le_sub_left (nsmul_le_nsmul_left hu hpow) p
  apply le_antisymm _ (le_inf (tcm_mask_nonneg hp k) (tcm_mask_nonneg hp k'))
  calc tcm_mask p u k ⊓ tcm_mask p u k'
      ≤ (p - t)⁻ ⊓ (2 • (p - t)⁺) := inf_le_inf h1 h2
    _ = 0 := by
        rw [inf_comm]
        exact tcm_nsmul_inf_eq_zero (posPart_nonneg _) (negPart_nonneg _)
          (posPart_inf_negPart_eq_zero (a := p - t)) 2

/-- 在比例带 `2^{k+1} • u ≤ p ≤ 2^{k+2} • u` 上 mask 恰为 `p`
（原文 §2 带投影论证中「`d_k = p` 在该带上」的纯格版本）。 -/
lemma tcm_mask_eq_of_band {p u : E} (hu : 0 ≤ u) {k : ℕ}
    (h1 : 2 ^ (k + 1) • u ≤ p) (h2 : p ≤ 2 ^ (k + 2) • u) :
    tcm_mask p u k = p := by
  -- 记 `a = 2^k • u`，各阈值化为 `a` 的倍数
  set a : E := 2 ^ k • u with ha
  have ha0 : 0 ≤ a := nsmul_nonneg hu _
  have e1 : 2 ^ (k + 1) • u = 2 • a := by
    rw [pow_succ, mul_nsmul]
  have e2 : 2 ^ (k + 2) • u = 2 • (2 • a) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ, mul_nsmul, e1]
  have e3 : 2 ^ (k + 3) • u = 2 • (2 • (2 • a)) := by
    rw [show k + 3 = (k + 2) + 1 from rfl, pow_succ, mul_nsmul, e2]
  rw [e1] at h1; rw [e2] at h2
  apply le_antisymm (tcm_mask_le_p p u k)
  unfold tcm_mask
  rw [e3]
  apply le_inf (le_inf le_rfl ?_) ?_
  · -- `p ≤ 2 • (p - a)⁺`：此时 `p - a ≥ a ≥ 0`
    have haa : a ≤ 2 • a := by
      rw [two_nsmul]; exact le_add_of_nonneg_right ha0
    have hpa : (p - a)⁺ = p - a := by
      rw [posPart_def]
      exact sup_eq_left.mpr (sub_nonneg.mpr (haa.trans h1))
    rw [hpa, two_nsmul]
    have hap : a ≤ p - a :=
      le_sub_iff_add_le.mpr (by rw [← two_nsmul]; exact h1)
    calc p = (p - a) + a := (sub_add_cancel p a).symm
      _ ≤ (p - a) + (p - a) := add_le_add_right hap _
  · -- `p ≤ (8a - p)⁺`：此时 `8a - p ≥ p ≥ 0`
    have h8 : p ≤ 2 • (2 • (2 • a)) - p := by
      apply le_sub_iff_add_le.mpr
      calc p + p ≤ 2 • (2 • a) + 2 • (2 • a) := add_le_add h2 h2
        _ = 2 • (2 • (2 • a)) := (two_nsmul _).symm
    exact le_trans h8 (le_posPart _)

/-- 三色不交性（主引理）：`u_i` 两两不交时，同色 mask 两两不交。
同 `i` 靠指标差 `≥ 3` 的正负部不交，异 `i` 靠 `mask ≤ 2^{k+3} • u_i`
与缩放保持不交性。 -/
theorem tcm_three_colour_disjoint {ι : Type*} {p u : ι → E}
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, 0 ≤ u i)
    (hdisj : ∀ i j, i ≠ j → u i ⊓ u j = 0)
    {i j : ι} {k k' : ℕ} (hc : k % 3 = k' % 3) (hne : (i, k) ≠ (j, k')) :
    tcm_mask (p i) (u i) k ⊓ tcm_mask (p j) (u j) k' = 0 := by
  by_cases hij : i = j
  · subst hij
    have hk : k ≠ k' := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hk with h | h
    · exact tcm_mask_inf_eq_zero_of_le (hp i) (hu i) (by omega)
    · rw [inf_comm]
      exact tcm_mask_inf_eq_zero_of_le (hp i) (hu i) (by omega)
  · apply le_antisymm _
      (le_inf (tcm_mask_nonneg (hp i) k) (tcm_mask_nonneg (hp j) k'))
    calc tcm_mask (p i) (u i) k ⊓ tcm_mask (p j) (u j) k'
        ≤ (2 ^ (k + 3) • u i) ⊓ (2 ^ (k' + 3) • u j) :=
          inf_le_inf (tcm_mask_le_pow (hp i) (hu i) k)
            (tcm_mask_le_pow (hp j) (hu j) k')
      _ = 0 := tcm_nsmul_inf_nsmul_eq_zero (hu i) (hu j) (hdisj i j hij) _ _

/-- 有限并界（原文 §3）：有限个 mask 的并不超过相应 `p_i` 的并。 -/
lemma tcm_finset_sup_mask_le {ι : Type*} {p u : ι → E} {k : ι → ℕ}
    {s : Finset ι} (hs : s.Nonempty) :
    s.sup' hs (fun i => tcm_mask (p i) (u i) (k i)) ≤ s.sup' hs p :=
  Finset.sup'_le hs _ fun i hi =>
    (tcm_mask_le_p (p i) (u i) (k i)).trans (Finset.le_sup' p hi)
