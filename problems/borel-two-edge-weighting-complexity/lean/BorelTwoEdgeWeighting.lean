import Mathlib.Tactic.Common

/-!
# Borel 二边权：§1 有限 gadget

原文 `BorelTwoEdgeWeightingComplexity.md` §1 中两个固定有限 gadget 的局部约束。
边权取值于 `{1,2}`，顶点和为关联边权之和，proper 指相邻顶点和不同。
私有顶点无 gadget 外邻居，故其顶点和只由下列边权决定；顶点的外部和不进入陈述。

形式化范围：
- 三角形 gadget：proper 时它对顶点的贡献恰为 `3`，及原文显式标号；
- forced-weight-2 gadget：proper 时桥边权必为 `2`（按原文 J 度数两情形论证），
  及原文显式合法标号（私有和为 `7,6,5,4`）。
未做：禁根和 gadget（`k ∈ {17,18,19}`）、§2 Borel 等价、§3 复杂性。
-/

namespace Bw

/-- 边权合法：取值于 `{1,2}`。 -/
def IsW (w : ℕ) : Prop := w = 1 ∨ w = 2

/-- 权写成 `1 + a`，其中 `a ∈ {0,1}` 为权 `2` 边的指示。 -/
theorem bw_sub_one {w : ℕ} (h : IsW w) : ∃ a, w = 1 + a ∧ a ≤ 1 :=
  ⟨w - 1, by have h' : w = 1 ∨ w = 2 := h; omega, by have h' : w = 1 ∨ w = 2 := h; omega⟩

/-- 三角形 gadget：顶 `x` 与私有顶点 `a, b`，边权依次为 `w_xa, w_xb, w_ab`。
`a, b` 相邻且和不同，则 `w_xa ≠ w_xb`，故对顶点的贡献 `w_xa + w_xb = 3`。 -/
theorem bw_tri_contrib {p q r : ℕ} (hp : IsW p) (hq : IsW q) (_hr : IsW r)
    (h : p + r ≠ q + r) : p + q = 3 := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

/-- 三角形 gadget 的显式标号：`w_xa = 2, w_xb = w_ab = 1`，
私有和为 `3, 2`（相邻不同），贡献为 `3`；顶和大于 `3` 时对顶边亦 proper。 -/
theorem bw_tri_label : IsW 2 ∧ IsW 1 ∧ IsW 1 ∧ (2 + 1 ≠ 1 + 1) ∧ 2 + 1 = 3 :=
  ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl, by decide, rfl⟩

/-- forced-weight-2 gadget：顶 `x` 经桥边 `xc` 连私有完全图 `c d e f`。
边权依次为桥 `t` 与内部 `w_cd, w_ce, w_cf, w_de, w_df, w_ef`。
若 `c, d, e, f` 两两和不同（内部边皆 proper），则桥权 `t = 2`。

原文路线：设 `J` 为内部权 `2` 边构成的图，`u = w - 1 ∈ {0,1}` 为其邻接指示。
若 `t = 1`，则 `σ_d = 3 + deg_J d` 等，`σ_c = 4 + deg_J c`；
`d, e, f` 成三角形故三度数两两不同且属于 `{0,1,2,3}`，
又无图同时有孤立点与三度点，故三度数或为 `{0,1,2}` 或为 `{1,2,3}`。
前一情形度数和为 `3`，总度数和为偶数且 `c` 与孤立点不连，得 `deg_J c = 1`，
`σ_c = 5` 等于二度点的和；后一情形度数和为 `6`，`c` 连三度点、不连一度点，
得 `deg_J c = 2`，`σ_c = 6` 等于三度点的和。两情形皆与 proper 矛盾。 -/
theorem bw_forced_bridge {t p q r s u v : ℕ}
    (ht : IsW t) (hp : IsW p) (hq : IsW q) (hr : IsW r)
    (hs : IsW s) (hu : IsW u) (hv : IsW v)
    (h_cd : t + p + q + r ≠ p + s + u)
    (h_ce : t + p + q + r ≠ q + s + v)
    (h_cf : t + p + q + r ≠ r + u + v)
    (h_de : p + s + u ≠ q + s + v)
    (h_df : p + s + u ≠ r + u + v)
    (h_ef : q + s + v ≠ r + u + v) : t = 2 := by
  -- J 邻接指示：权 2 记 1，权 1 记 0；J 度数即指示之和。
  obtain ⟨a, ha⟩ := bw_sub_one hp
  obtain ⟨b, hb⟩ := bw_sub_one hq
  obtain ⟨c, hc⟩ := bw_sub_one hr
  obtain ⟨d, hd⟩ := bw_sub_one hs
  obtain ⟨e, he⟩ := bw_sub_one hu
  obtain ⟨f, hf⟩ := bw_sub_one hv
  -- 反设桥权为 1；以下 deg 依次为 c, d, e, f 的 J 度数，σ_c = 4 + deg_c 等。
  rcases ht with rfl | rfl
  · -- J 度数：c 为 a+b+c，d 为 a+d+e，e 为 b+d+f，f 为 c+e+f；
    -- σ_c = 4 + (a+b+c)，σ_d = 3 + (a+d+e) 等。
    -- d, e, f 三度数两两不同（σ 相差同一常数 3）。
    have h_dist : a + d + e ≠ b + d + f ∧ a + d + e ≠ c + e + f ∧
        b + d + f ≠ c + e + f := by omega
    -- 无图同时有孤立点与三度点：三度点与孤立点相邻即矛盾。
    have h_no : ¬ ((a + d + e = 0 ∨ b + d + f = 0 ∨ c + e + f = 0) ∧
        (a + d + e = 3 ∨ b + d + f = 3 ∨ c + e + f = 3)) := by omega
    -- 故三度数为 {0,1,2} 或 {1,2,3}，度数和为 3 或 6。
    have h_sum : (a + d + e) + (b + d + f) + (c + e + f) = 3 ∨
        (a + d + e) + (b + d + f) + (c + e + f) = 6 := by omega
    rcases h_sum with h | h
    · -- {0,1,2} 情形：总度数和偶且 c 不连孤立点，得 deg_c = 1，σ_c = 5，
      -- 等于二度点的和，与 proper 矛盾。
      have h_c : a + b + c = 1 := by omega
      omega
    · -- {1,2,3} 情形：c 连三度点、不连一度点，得 deg_c = 2，σ_c = 6，
      -- 等于三度点的和，与 proper 矛盾。
      have h_c : a + b + c = 2 := by omega
      omega
  · rfl

/-- forced-weight-2 gadget 的显式合法标号（原文）：
桥与 `cd, ce, de, df` 权 `2`，`cf, ef` 权 `1`；
私有和依次为 `7, 6, 5, 4`，两两不同，桥贡献恰 `2`，
顶和异于 `7` 时桥边亦 proper。 -/
theorem bw_forced_label :
    IsW 2 ∧ IsW 2 ∧ IsW 2 ∧ IsW 1 ∧ IsW 2 ∧ IsW 2 ∧ IsW 1 ∧
    2 + 2 + 2 + 1 = 7 ∧ 2 + 2 + 2 = 6 ∧ 2 + 2 + 1 = 5 ∧ 1 + 2 + 1 = 4 ∧
    (7 : ℕ) ≠ 6 ∧ (7 : ℕ) ≠ 5 ∧ (7 : ℕ) ≠ 4 ∧ (6 : ℕ) ≠ 5 ∧ (6 : ℕ) ≠ 4 ∧ (5 : ℕ) ≠ 4 := by
  refine ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl,
    Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Bw
