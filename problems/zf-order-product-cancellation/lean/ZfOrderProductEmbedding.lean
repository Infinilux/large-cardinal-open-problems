import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sum.Order
import Mathlib.Tactic

/-!
# 线性序乘积消去反例的代数构造：显式嵌入 `XY ≤ ZW`

形式化范围：原文 §1 的均匀代数构造。对任意线性序 `A`（原文取无端点
稠密序；嵌入本身只用线性序与 `A` 非空，稠密性是 §2 障碍论证才需要
的，此处取最弱强度），按原文定义

* `B = {(l,r) : l < r}`，两坐标皆反序、第一坐标优先；
* `L = Σ_{a} A_{≥a}`、`R = Σ_{a} A_{≤a}`（锚点反序、内坐标正序），
  `Z = L + R`；
* `Y = Σ_{β∈B} 2`，`W = Σ_{β=(l,r)∈B} (A_{<l} + 1 + A_{>r})`；
* 乘积为反字典序（第一因子为纤维、第二因子为指标）。

主定理 `zpc_e_strictMono`：固定 `z₀ ∈ Z`，原文的分段映射
`e : XY → ZW`（`x<l` 进 `W` 块左部、`x≥l` 进中心纤维的 `L`、
`x≤r` 进中心纤维的 `R`、`x>r` 进 `W` 块右部）严格递增，
从而单射，即 `XY ≤ ZW`。证明完全按原文验证：不同 `B` 指标由外层
指标保序；同一 `β` 的两份 `A` 切成
`A_{<l} + A_{≥l} + A_{≤r} + A_{>r}` 逐段保序。

未做：§2 饱和序上的支撑障碍（`X ≰ Z`、`Y ≰ W`）、§3 对称扩张与
`DC_{<κ}` 保持、§4 Mostowski 模型与 Pincus 转移、§5 良序共尾子集
下的正向消去。Lean 含选择公理，本文件只形式化 §1 的显式构造，
不声称任何 ZF 内结论。
-/

namespace Zpc

variable {A : Type*} [LinearOrder A]

/-- `B`：`l < r` 的序对，两坐标皆反序、第一坐标优先
（编码为 `Aᵒᵈ ×ₗ Aᵒᵈ` 的子类型）。 -/
abbrev zpc_B (A : Type*) [LinearOrder A] :=
  {p : Aᵒᵈ ×ₗ Aᵒᵈ // OrderDual.ofDual (ofLex p).1 < OrderDual.ofDual (ofLex p).2}

/-- `β = (l, r) ∈ B` 的左端点。 -/
def zpc_l (β : zpc_B A) : A := OrderDual.ofDual (ofLex β.1).1

/-- `β = (l, r) ∈ B` 的右端点。 -/
def zpc_r (β : zpc_B A) : A := OrderDual.ofDual (ofLex β.1).2

theorem zpc_l_lt_r (β : zpc_B A) : zpc_l β < zpc_r β := β.2

/-- `L = Σ_a A_{≥a}`：锚点反序、内坐标正序。 -/
abbrev zpc_L (A : Type*) [LinearOrder A] :=
  {p : Aᵒᵈ ×ₗ A // OrderDual.ofDual (ofLex p).1 ≤ (ofLex p).2}

/-- `R = Σ_a A_{≤a}`：锚点反序、内坐标正序。 -/
abbrev zpc_R (A : Type*) [LinearOrder A] :=
  {p : Aᵒᵈ ×ₗ A // (ofLex p).2 ≤ OrderDual.ofDual (ofLex p).1}

/-- `Z = L + R`。 -/
abbrev zpc_Z (A : Type*) [LinearOrder A] := zpc_L A ⊕ₗ zpc_R A

/-- `W = Σ_{β=(l,r)} (A_{<l} + 1 + A_{>r})`：块内左部、中心单点、
右部依次以 `inl x`、`inr (inl ())`、`inr (inr x)` 编码，
约束只限制左右两部的内坐标。 -/
abbrev zpc_W (A : Type*) [LinearOrder A] :=
  {p : zpc_B A ×ₗ (A ⊕ₗ (Unit ⊕ₗ A)) //
    (∀ x, (ofLex p).2 = toLex (Sum.inl x) → x < zpc_l (ofLex p).1) ∧
    (∀ x, (ofLex p).2 = toLex (Sum.inr (Sum.inr x)) → zpc_r (ofLex p).1 < x)}

/-- `XY`：`X = A` 的拷贝以 `Y = Σ_{β∈B} 2` 为指标（反字典序）。 -/
abbrev zpc_XY (A : Type*) [LinearOrder A] := (zpc_B A ×ₗ Fin 2) ×ₗ A

/-- `ZW`：`Z` 的拷贝以 `W` 为指标（反字典序）。 -/
abbrev zpc_ZW (A : Type*) [LinearOrder A] := zpc_W A ×ₗ zpc_Z A

/-- `W` 块 `β` 的左部元素 `ℓ_β(x)`（`x < l`）。 -/
def zpc_wl (β : zpc_B A) (x : A) (h : x < zpc_l β) : zpc_W A :=
  ⟨toLex (β, toLex (Sum.inl x)), fun _ hx => by
    injection hx with hx; simp only [ofLex_toLex]; exact hx ▸ h,
    fun _ hx => by injection hx⟩

/-- `W` 块 `β` 的中心单点 `c_β`。 -/
def zpc_wc (β : zpc_B A) : zpc_W A :=
  ⟨toLex (β, toLex (Sum.inr (Sum.inl ()))), fun _ hx => by injection hx,
    fun _ hx => by injection hx with hx; injection hx⟩

/-- `W` 块 `β` 的右部元素 `r_β(x)`（`x > r`）。 -/
def zpc_wr (β : zpc_B A) (x : A) (h : zpc_r β < x) : zpc_W A :=
  ⟨toLex (β, toLex (Sum.inr (Sum.inr x))), fun _ hx => by injection hx,
    fun _ hx => by
      injection hx with hx; injection hx with hx
      simp only [ofLex_toLex]; exact hx ▸ h⟩

/-- `Z` 的 `L` 部元素：锚点 `a`、内坐标 `x ≥ a`。 -/
def zpc_zl (a x : A) (h : a ≤ x) : zpc_Z A :=
  toLex (Sum.inl ⟨toLex (OrderDual.toDual a, x), h⟩)

/-- `Z` 的 `R` 部元素：锚点 `a`、内坐标 `x ≤ a`。 -/
def zpc_zr (a x : A) (h : x ≤ a) : zpc_Z A :=
  toLex (Sum.inr ⟨toLex (OrderDual.toDual a, x), h⟩)

/-- 原文 §1 的分段嵌入 `e : XY → ZW`，`z₀ ∈ Z` 固定任取。 -/
def zpc_e (z₀ : zpc_Z A) : zpc_XY A → zpc_ZW A
  | ⟨⟨β, i⟩, x⟩ =>
    if i = 0 then
      if h : x < zpc_l β then toLex (zpc_wl β x h, z₀)
      else toLex (zpc_wc β, zpc_zl (zpc_l β) x (le_of_not_gt h))
    else
      if h : x ≤ zpc_r β then toLex (zpc_wc β, zpc_zr (zpc_r β) x h)
      else toLex (zpc_wr β x (lt_of_not_ge h), z₀)

theorem zpc_e_zero (z₀ : zpc_Z A) (β : zpc_B A) (x : A) :
    zpc_e z₀ ⟨⟨β, 0⟩, x⟩ =
      if h : x < zpc_l β then toLex (zpc_wl β x h, z₀)
      else toLex (zpc_wc β, zpc_zl (zpc_l β) x (le_of_not_gt h)) := rfl

theorem zpc_e_one (z₀ : zpc_Z A) (β : zpc_B A) (x : A) :
    zpc_e z₀ ⟨⟨β, 1⟩, x⟩ =
      if h : x ≤ zpc_r β then toLex (zpc_wc β, zpc_zr (zpc_r β) x h)
      else toLex (zpc_wr β x (lt_of_not_ge h), z₀) := by
  simp [zpc_e]

/-! ### 比较引理：字典序第一、第二坐标 -/

theorem zpc_lex_fst {α β : Type*} [LinearOrder α] [LinearOrder β]
    {a a' : α} (b b' : β) (h : a < a') : toLex (a, b) < toLex (a', b') :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

theorem zpc_lex_snd {α β : Type*} [LinearOrder α] [LinearOrder β]
    (a : α) {b b' : β} (h : b < b') : toLex (a, b) < toLex (a, b') :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩)

/-- `W` 中块指标更小则元素更小（与块内位置无关）。 -/
theorem zpc_w_lt_of_fst_lt {w w' : zpc_W A}
    (h : (ofLex w.1).1 < (ofLex w'.1).1) : w < w' := by
  show w.1 < w'.1
  rw [← toLex_ofLex w.1, ← toLex_ofLex w'.1]
  exact zpc_lex_fst _ _ h

theorem zpc_wl_lt_wc (β : zpc_B A) (x : A) (h : x < zpc_l β) :
    zpc_wl β x h < zpc_wc β :=
  zpc_lex_snd β (Sum.Lex.inl_lt_inr x _)

theorem zpc_wl_lt_wr (β : zpc_B A) (x y : A) (h : x < zpc_l β)
    (h' : zpc_r β < y) : zpc_wl β x h < zpc_wr β y h' :=
  zpc_lex_snd β (Sum.Lex.inl_lt_inr x _)

theorem zpc_wc_lt_wr (β : zpc_B A) (y : A) (h' : zpc_r β < y) :
    zpc_wc β < zpc_wr β y h' :=
  zpc_lex_snd β (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr () y))

theorem zpc_wl_lt_wl (β : zpc_B A) {x y : A} (h : x < zpc_l β)
    (h' : y < zpc_l β) (hxy : x < y) : zpc_wl β x h < zpc_wl β y h' :=
  zpc_lex_snd β (Sum.Lex.inl_lt_inl_iff.mpr hxy)

theorem zpc_wr_lt_wr (β : zpc_B A) {x y : A} (h : zpc_r β < x)
    (h' : zpc_r β < y) (hxy : x < y) : zpc_wr β x h < zpc_wr β y h' :=
  zpc_lex_snd β (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mpr hxy))

/-- `Z` 中 `L` 部整体在 `R` 部之前。 -/
theorem zpc_zl_lt_zr (a x a' y : A) (h : a ≤ x) (h' : y ≤ a') :
    zpc_zl a x h < zpc_zr a' y h' :=
  Sum.Lex.inl_lt_inr _ _

theorem zpc_zl_lt_zl (a : A) {x y : A} (h : a ≤ x) (h' : a ≤ y)
    (hxy : x < y) : zpc_zl a x h < zpc_zl a y h' :=
  Sum.Lex.inl_lt_inl_iff.mpr (zpc_lex_snd _ hxy)

theorem zpc_zr_lt_zr (a : A) {x y : A} (h : x ≤ a) (h' : y ≤ a)
    (hxy : x < y) : zpc_zr a x h < zpc_zr a y h' :=
  Sum.Lex.inr_lt_inr_iff.mpr (zpc_lex_snd _ hxy)

/-! ### 主定理 -/

/-- 原文 §1：分段映射 `e : XY → ZW` 严格递增，即 `XY ≤ ZW`。
不同 `B` 指标由外层指标保序；同一 `β` 时两份 `A` 切成
`A_{<l} + A_{≥l} + A_{≤r} + A_{>r}`，前、后段进 `W` 块的左、右部，
中两段进中心纤维 `c_β` 处的 `L`、`R`，逐段及跨界皆保序。 -/
theorem zpc_e_strictMono (z₀ : zpc_Z A) : StrictMono (zpc_e z₀) := by
  intro s t hst
  obtain ⟨⟨β, i⟩, x⟩ := s
  obtain ⟨⟨β', j⟩, y⟩ := t
  rcases Prod.Lex.lt_iff.mp hst with h | ⟨h, hx⟩
  · -- 外层指标 `(β, i) < (β', j)`
    rcases Prod.Lex.lt_iff.mp h with hβ | ⟨rfl, hij⟩
    · -- `β < β'`：`W` 块指标决定
      simp only [zpc_e]
      split_ifs <;> exact zpc_lex_fst _ _ (zpc_w_lt_of_fst_lt hβ)
    · -- 同一 `β`，`i < j` 故 `i = 0, j = 1`：第一份的像在左部或中心
      -- 纤维的 `L`，第二份在中心纤维的 `R` 或右部
      have hi : i = 0 := by
        apply Fin.ext
        have h1 : i.val < j.val := hij
        have h2 := j.2
        simp only [Fin.val_zero]
        omega
      have hj : j = 1 := by
        apply Fin.ext
        have h1 : i.val < j.val := hij
        have h2 := j.2
        simp only [Fin.val_one]
        omega
      subst hi; subst hj
      rw [zpc_e_zero, zpc_e_one]
      split_ifs <;>
        first
          | exact zpc_lex_fst _ _ (zpc_wl_lt_wc _ _ _)
          | exact zpc_lex_fst _ _ (zpc_wl_lt_wr _ _ _ _ _)
          | exact zpc_lex_fst _ _ (zpc_wc_lt_wr _ _ _)
          | exact zpc_lex_snd _ (zpc_zl_lt_zr _ _ _ _ _ _)
  · -- 同一外层指标，内坐标 `x < y`
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h
    have hi : i = 0 ∨ i = 1 := by
      by_cases h0 : i = 0
      · exact Or.inl h0
      · refine Or.inr (Fin.ext ?_)
        have h1 : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
        have h2 := i.2
        simp only [Fin.val_one]
        omega
    rcases hi with rfl | rfl
    · simp only [zpc_e_zero]
      split_ifs <;>
        first
          | exact zpc_lex_fst _ _ (zpc_wl_lt_wl _ _ _ hx)
          | exact zpc_lex_fst _ _ (zpc_wl_lt_wc _ _ _)
          | exact zpc_lex_snd _ (zpc_zl_lt_zl _ _ _ hx)
          | exact absurd ((by assumption : x < y).trans
              (by assumption : y < zpc_l β)) (by assumption)
    · simp only [zpc_e_one]
      split_ifs <;>
        first
          | exact zpc_lex_snd _ (zpc_zr_lt_zr _ _ _ hx)
          | exact zpc_lex_fst _ _ (zpc_wc_lt_wr _ _ _)
          | exact zpc_lex_fst _ _ (zpc_wr_lt_wr _ _ _ hx)
          | exact absurd ((lt_of_not_ge (by assumption : ¬x ≤ zpc_r β)).trans
              ((by assumption : x < y).trans_le
                (by assumption : y ≤ zpc_r β))) (lt_irrefl _)

/-- `XY ≤ ZW`：存在严格递增（从而单射）的映射 `XY → ZW`。
只需 `A` 非空以固定 `z₀ ∈ Z`，不需要稠密性。 -/
theorem zpc_exists_strictMono [Nonempty A] :
    ∃ e : zpc_XY A → zpc_ZW A, StrictMono e := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨zpc_e (zpc_zl a a le_rfl), zpc_e_strictMono _⟩

end Zpc
