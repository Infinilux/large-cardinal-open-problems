import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

/-!
# 分块掩码与查表（原文 §2）

原文：`adjacent-math/translucent-automata/paper/LinearWordRAMMembership.md` §2
「Small blocks and an explicit table」。

覆盖范围：块长 `B = max(1, ⌊log₂ n / 2⌋)` 及其界；每块的 `B` 位掩码
（第 `j` 位记录块内偏移 `j` 处是否有剩余字母）及其取值范围与逐位刻画；
公共查表 `T(m,b)` = 掩码 `m` 中 ≥ `b` 的最小置位位（无则 `none`，对应原文 ∞）
的展开式与 `some`/`none` 刻画；建表成本 `O(2^B B²)` 的抽象字操作计数及关键界
`≤ 8(n+1)`（即原文 `O(n)`）；分块数 `N = ⌈n/B⌉` 的几何小引理
（位置的块号/偏移分解）。

未做：§2 中 RAM 指令层面的构造细节（枚举掩码、行首地址预计算、删除时减 `2^j`），
§3 并查集、§4 摊还界。本文件不 import §1 的 `TranslucentSim`，接口供主组装使用。
全文件无 `sorry`、无 `noncomputable` 实例。
-/

namespace Ta

/-- 块长 `B = max(1, ⌊log₂ n / 2⌋)`（原文 §2）。 -/
def ta_B (n : ℕ) : ℕ := max 1 (Nat.log2 n / 2)

theorem ta_B_pos (n : ℕ) : 1 ≤ ta_B n := le_max_left _ _

theorem ta_two_B_le (n : ℕ) : 2 * ta_B n ≤ Nat.log2 n + 2 := by
  unfold ta_B; omega

/-- `B` 位掩码：第 `j` 位（`j < B`）为 `P j`（块内偏移 `j` 处是否有剩余字母）。 -/
def ta_mask (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | B + 1 => ta_mask P B ||| (if P B then 2 ^ B else 0)

theorem ta_mask_lt (P : ℕ → Bool) (B : ℕ) : ta_mask P B < 2 ^ B := by
  induction B with
  | zero => simp [ta_mask]
  | succ B ih =>
    rw [ta_mask]
    apply Nat.or_lt_two_pow
    · exact ih.trans (Nat.pow_lt_pow_succ (by decide))
    · split
      · exact Nat.pow_lt_pow_succ (by decide)
      · exact pow_pos (by decide) _

theorem ta_testBit_mask (P : ℕ → Bool) {B j : ℕ} (hj : j < B) :
    Nat.testBit (ta_mask P B) j = P j := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [ta_mask, Nat.testBit_lor]
    rcases eq_or_ne j B with rfl | hne
    · have h0 : Nat.testBit (ta_mask P j) j = false :=
        Nat.testBit_eq_false_of_lt (ta_mask_lt P j)
      cases hP : P j <;> simp [h0]
    · have hjB : j < B := by omega
      cases hP : P B <;> simp [ih hjB, Nat.testBit_two_pow_of_ne (Ne.symm hne)]

/-- 查表的燃料版扫描：从偏移 `b` 起向右找第一个置位位，至多扫 `k` 步。 -/
private def ta_scan : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | k + 1, B, m, b =>
      if b < B then
        if Nat.testBit m b then some b else ta_scan k B m (b + 1)
      else none

/-- 查表 `T(m,b)`：掩码 `m` 中满足 `b ≤ j < B` 的最小置位位 `j`，无则 `none`。 -/
def ta_table (B m b : ℕ) : Option ℕ := ta_scan (B - b) B m b

theorem ta_table_eq (B m b : ℕ) :
    ta_table B m b =
      if b < B then
        if Nat.testBit m b then some b else ta_table B m (b + 1)
      else none := by
  unfold ta_table
  by_cases hb : b < B
  · have h1 : B - b = (B - (b + 1)) + 1 := by omega
    rw [h1]; simp [ta_scan, hb]
  · have h1 : B - b = 0 := by omega
    rw [h1]; simp [ta_scan, hb]

/-- 扫描的完整刻画（燃料足够时）：`some j` 即最小置位位，`none` 即区间内无置位位。 -/
private theorem ta_scan_spec {k B m b : ℕ} (hk : B - b ≤ k) :
    (∀ j, ta_scan k B m b = some j ↔
      b ≤ j ∧ j < B ∧ Nat.testBit m j = true ∧
        ∀ i, b ≤ i → i < j → Nat.testBit m i = false) ∧
    (ta_scan k B m b = none ↔
      ∀ j, b ≤ j → j < B → Nat.testBit m j = false) := by
  induction k generalizing b with
  | zero =>
    have hBb : B ≤ b := by omega
    constructor
    · intro j
      constructor
      · simp [ta_scan]
      · rintro ⟨h1, h2, -, -⟩; exfalso; omega
    · constructor
      · intro _ j h1 h2; exfalso; omega
      · intro _; rfl
  | succ k ih =>
    by_cases hb : b < B
    · by_cases ht : Nat.testBit m b = true
      · have hscan : ta_scan (k + 1) B m b = some b := by simp [ta_scan, hb, ht]
        rw [hscan]
        constructor
        · intro j
          constructor
          · intro h
            have hjb : b = j := Option.some.inj h
            subst hjb
            exact ⟨le_refl b, hb, ht, fun i h1 h2 => by exfalso; omega⟩
          · rintro ⟨h1, h2, h3, h4⟩
            by_cases hbj : b < j
            · rw [h4 b (le_refl b) hbj] at ht; simp at ht
            · have hjb : j = b := by omega
              subst hjb; rfl
        · constructor
          · intro h; exact (Option.some_ne_none b h).elim
          · intro h
            have h' := h b (le_refl b) hb
            rw [ht] at h'; simp at h'
      · have htf : Nat.testBit m b = false := by
          revert ht; cases Nat.testBit m b <;> simp
        have hscan : ta_scan (k + 1) B m b = ta_scan k B m (b + 1) := by
          simp [ta_scan, hb, htf]
        rw [hscan]
        obtain ⟨ih1, ih2⟩ := ih (b := b + 1) (by omega)
        constructor
        · intro j
          rw [ih1 j]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            refine ⟨by omega, h2, h3, fun i hi1 hi2 => ?_⟩
            rcases eq_or_ne i b with rfl | hne
            · exact htf
            · exact h4 i (by omega) hi2
          · rintro ⟨h1, h2, h3, h4⟩
            have hbj : b < j := by
              by_contra hc
              have hjb : j = b := by omega
              subst hjb; rw [htf] at h3; simp at h3
            exact ⟨by omega, h2, h3, fun i hi1 hi2 => h4 i (by omega) hi2⟩
        · rw [ih2]
          constructor
          · intro h j h1 h2
            rcases eq_or_ne j b with rfl | hne
            · exact htf
            · exact h j (by omega) h2
          · intro h j h1 h2; exact h j (by omega) h2
    · have hscan : ta_scan (k + 1) B m b = none := by simp [ta_scan, hb]
      rw [hscan]
      constructor
      · intro j
        constructor
        · simp
        · rintro ⟨h1, h2, -, -⟩; exfalso; omega
      · constructor
        · intro _ j h1 h2; exfalso; omega
        · intro _; rfl

theorem ta_table_eq_some_iff {B m b j : ℕ} :
    ta_table B m b = some j ↔
      b ≤ j ∧ j < B ∧ Nat.testBit m j = true ∧
        ∀ i, b ≤ i → i < j → Nat.testBit m i = false :=
  (ta_scan_spec (k := B - b) (le_refl _)).1 j

theorem ta_table_eq_none_iff {B m b : ℕ} :
    ta_table B m b = none ↔
      ∀ j, b ≤ j → j < B → Nat.testBit m j = false :=
  (ta_scan_spec (k := B - b) (le_refl _)).2

/-- 建表成本的抽象字操作计数：枚举 `2^B` 个掩码、每掩码扫 `B` 个偏移、每偏移扫 `B` 位，
即原文的 `O(2^B B²)`。 -/
def ta_table_cost (B : ℕ) : ℕ := 2 ^ B * B * B

private theorem ta_linear_le (B : ℕ) : 2 * B + 1 ≤ 2 * 2 ^ B := by
  induction B with
  | zero => decide
  | succ B ih =>
    have hpow : (2 : ℕ) ^ (B + 1) = 2 ^ B * 2 := pow_succ 2 B
    have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    omega

private theorem ta_sq_le (B : ℕ) : B * B ≤ 2 * 2 ^ B := by
  induction B with
  | zero => decide
  | succ B ih =>
    have hexp : (B + 1) * (B + 1) = B * B + (2 * B + 1) := by ring
    have hpow : (2 : ℕ) ^ (B + 1) = 2 ^ B * 2 := pow_succ 2 B
    have hlin := ta_linear_le B
    omega

/-- 关键界：块长取 `ta_B n` 时建表成本 `≤ 8(n+1)`，即原文 `O(2^B B²) = O(n)`。 -/
theorem ta_table_cost_le (n : ℕ) : ta_table_cost (ta_B n) ≤ 8 * (n + 1) := by
  cases n with
  | zero => simp [ta_table_cost, ta_B]
  | succ n =>
    set B := ta_B (n + 1) with hBdef
    have hcost : ta_table_cost B ≤ 2 * 2 ^ (2 * B) := by
      calc ta_table_cost B = 2 ^ B * (B * B) := by unfold ta_table_cost; ring
        _ ≤ 2 ^ B * (2 * 2 ^ B) := Nat.mul_le_mul_left _ (ta_sq_le B)
        _ = 2 * 2 ^ (2 * B) := by
            rw [show 2 * B = B + B from by omega, pow_add]; ring
    have hpowle : 2 ^ (2 * B) ≤ 4 * (n + 1) := by
      calc 2 ^ (2 * B) ≤ 2 ^ (Nat.log2 (n + 1) + 2) :=
            Nat.pow_le_pow_right (by decide) (ta_two_B_le (n + 1))
        _ = 4 * 2 ^ Nat.log2 (n + 1) := by rw [pow_add]; ring
        _ ≤ 4 * (n + 1) :=
            Nat.mul_le_mul_left 4 (by
              rw [Nat.log2_eq_log_two]
              exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
    omega

/-- 分块数 `N = ⌈n / B⌉ = (n + B - 1) / B`（原文 §2）。 -/
def ta_N (n B : ℕ) : ℕ := (n + B - 1) / B

theorem ta_le_N_mul {n B : ℕ} (hB : 1 ≤ B) : n ≤ ta_N n B * B := by
  have h := Nat.div_add_mod (n + B - 1) B
  have hmod : (n + B - 1) % B < B := Nat.mod_lt _ (by omega)
  have hcomm : ta_N n B * B = B * ((n + B - 1) / B) := by unfold ta_N; ring
  rw [hcomm]; omega

theorem ta_N_le {n B : ℕ} (hB : 1 ≤ B) : ta_N n B ≤ n + 1 := by
  have hlt : ta_N n B < n + 2 := by
    unfold ta_N
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have key : n + B ≤ (n + 2) * B := by
      calc n + B ≤ n * B + B :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right n (by omega)) B
        _ = (n + 1) * B := by ring
        _ ≤ (n + 2) * B := Nat.mul_le_mul_right B (by omega)
    omega
  omega

/-- 位置 `x < n` 的块号 `x / B` 落在 `N` 块之内。 -/
theorem ta_div_lt_N {n B x : ℕ} (hB : 1 ≤ B) (hx : x < n) : x / B < ta_N n B := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have h := ta_le_N_mul (n := n) (B := B) hB
  omega

/-- 位置分解：`x = (x / B) * B + x % B`（块号 × 块长 + 块内偏移），且偏移 `< B`。 -/
theorem ta_pos_decomp {B x : ℕ} (hB : 1 ≤ B) :
    x = (x / B) * B + x % B ∧ x % B < B :=
  ⟨by rw [mul_comm]; exact (Nat.div_add_mod x B).symm, Nat.mod_lt x (by omega)⟩

end Ta
