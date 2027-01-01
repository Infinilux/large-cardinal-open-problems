import InfinitePowersNotGappy

/-!
# 一般障碍（原文 “A more general obstruction” 一节）

整题覆盖：与 `InfinitePowersNotGappy.lean` 合起来形式化原文全部
数学结论——主反例（单生成子代数即自然数倍、`a ↦ ⟨a⟩` 单射、
`(ℕ, +, max, 0)` 的无限幂见证）以及本文件的一般充分条件：
带 distinguished 常元 `0` 与项定义偏序、`0` 为底元的簇中，若
(1) 无变量项恒取值 `0` 且 `⟨0⟩ = {0}`；
(2) 每个一元项或恒为 `0`、或逐点扩张（`x ≤ t(x)`），
则 `a ↦ ⟨a⟩` 单射，从而不可数代数不可能只有可数多个子代数
（非 gappy）。并验证主反例的簇 `𝒱` 满足这两条：其一元项
（签名 `(+, ∨, 0)`）在整个簇上恰为输入的非负整数倍。

抽象层把一元项族写成求值映射 `ev : T → A → A`，单生成子代数
`⟨a⟩ = {t(a)}`；条件 (1) 在此即 `∀ t, ev t 0 = 0`（把 `0`
代入一元项得到无变量项）。具体层用归纳类型给出 `𝒱` 的真实
一元项与无变量项并逐项分类，不是假设占位。

“在 ZF 中一致 gappy”这一元陈述本身不形式化；形式化的是原文
推出它的全部代数内容。无 `sorry`，无自定义公理。
-/

namespace GappyVarieties

section Abstract

variable {A T : Type*} [PartialOrder A] [Zero A] {ev : T → A → A}

/-- 抽象单生成子代数：全部一元项在 `a` 处的取值。 -/
def gv_gen (ev : T → A → A) (a : A) : Set A :=
  Set.range fun t => ev t a

omit [PartialOrder A] in
/-- 条件 (1) 的后半：`⟨0⟩ = {0}`。 -/
theorem gv_gen_zero (t0 : T) (h0 : ∀ t, ev t 0 = 0) :
    gv_gen ev (0 : A) = {0} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    show ev t 0 ∈ ({0} : Set A)
    rw [h0 t]
    rfl
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨t0, h0 t0⟩

/-- **一般障碍定理**：在条件 (1)（`ev t 0 = 0`，即无变量项
恒为 `0` 且 `⟨0⟩ = {0}`）与条件 (2)（每个一元项或恒为 `0`
或逐点扩张）下，`a ↦ ⟨a⟩` 单射。`0` 为底元这一条原文假设
在证明中用不到，故不列入（参数取最弱强度）；`𝒱` 中它成立，
见 `zero_le`。

证明按原文：`⟨a⟩ = ⟨b⟩` 且 `a, b ≠ 0` 时有项 `t, u` 使
`t(a) = b`、`u(b) = a`，二者都不是恒零项，故 `a ≤ b ≤ a`。 -/
theorem gv_gen_injective {idT : T} (hid : ∀ a, ev idT a = a)
    (h0 : ∀ t, ev t 0 = 0)
    (hdich : ∀ t, (∀ x, ev t x = 0) ∨ ∀ x, x ≤ ev t x) :
    Function.Injective (gv_gen ev) := by
  intro a b hab
  have hmem : ∀ x y : A, gv_gen ev x = gv_gen ev y →
      ∃ t, ev t y = x := by
    intro x y hxy
    have hx : x ∈ gv_gen ev y := by
      rw [← hxy]
      exact ⟨idT, hid x⟩
    exact hx
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨t, ht⟩ := hmem b 0 hab.symm
    rw [h0 t] at ht
    exact ht
  by_cases hb0 : b = 0
  · subst hb0
    obtain ⟨t, ht⟩ := hmem a 0 hab
    rw [h0 t] at ht
    exact absurd ht.symm ha0
  obtain ⟨t, ht⟩ := hmem b a hab.symm
  obtain ⟨u, hu⟩ := hmem a b hab
  have hle : ∀ (s : T) (x y : A), ev s x = y → y ≠ 0 → x ≤ y := by
    intro s x y hs hy
    rcases hdich s with hzero | hexp
    · exact absurd (hs ▸ hzero x) hy
    · rw [← hs]
      exact hexp x
  exact le_antisymm (hle t a b ht hb0) (hle u b a hu ha0)

/-- 推论：单生成子代数至多可数个的代数本身至多可数，
即该簇非 gappy 的代数内容。 -/
theorem gv_countable_of_countable_gen {idT : T}
    (hid : ∀ a, ev idT a = a) (h0 : ∀ t, ev t 0 = 0)
    (hdich : ∀ t, (∀ x, ev t x = 0) ∨ ∀ x, x ≤ ev t x)
    (h : (Set.range (gv_gen ev)).Countable) : Countable A := by
  have hinj := gv_gen_injective hid h0 hdich
  have : Countable (Set.range (gv_gen ev)) := h.to_subtype
  exact Function.Injective.countable
    (f := fun a : A => (⟨gv_gen ev a, a, rfl⟩ :
      Set.range (gv_gen ev)))
    (fun a b hab => hinj (Subtype.mk.injEq .. |>.mp hab))

end Abstract

section Concrete

variable {A : Type*} [VarietyV A]

/-- `𝒱` 签名 `(+, ∨, 0)` 的一元项。 -/
inductive GvTerm where
  | var : GvTerm
  | zero : GvTerm
  | add : GvTerm → GvTerm → GvTerm
  | sup : GvTerm → GvTerm → GvTerm

/-- 一元项在 `𝒱` 的代数中的求值。 -/
def gv_eval : GvTerm → A → A
  | .var, x => x
  | .zero, _ => 0
  | .add s t, x => gv_eval s x + gv_eval t x
  | .sup s t, x => gv_eval s x ⊔ gv_eval t x

/-- `𝒱` 签名的无变量项。 -/
inductive GvClosedTerm where
  | zero : GvClosedTerm
  | add : GvClosedTerm → GvClosedTerm → GvClosedTerm
  | sup : GvClosedTerm → GvClosedTerm → GvClosedTerm

/-- 无变量项的求值。 -/
def gv_evalClosed : GvClosedTerm → A
  | .zero => 0
  | .add s t => gv_evalClosed s + gv_evalClosed t
  | .sup s t => gv_evalClosed s ⊔ gv_evalClosed t

/-- 条件 (1) 前半：每个无变量项在 `𝒱` 的每个代数中取值 `0`。 -/
theorem gv_evalClosed_eq_zero (t : GvClosedTerm) :
    gv_evalClosed t = (0 : A) := by
  induction t with
  | zero => rfl
  | add s t ihs iht => rw [gv_evalClosed, ihs, iht, add_zero]
  | sup s t ihs iht =>
    rw [gv_evalClosed, ihs, iht, sup_idem]

/-- 幂链的并：`m • x ⊔ n • x = max m n • x`。 -/
theorem gv_nsmul_sup (m n : ℕ) (x : A) :
    m • x ⊔ n • x = max m n • x := by
  rcases le_total m n with h | h
  · rw [max_eq_right h]
    exact sup_eq_right.mpr (nsmul_le_nsmul h x)
  · rw [max_eq_left h]
    exact sup_eq_left.mpr (nsmul_le_nsmul h x)

/-- **一元项分类**：`𝒱` 的每个一元项在整个簇上是输入的
某个非负整数倍。 -/
theorem gv_term_classify (t : GvTerm) :
    ∃ n : ℕ, ∀ x : A, gv_eval t x = n • x := by
  induction t with
  | var => exact ⟨1, fun x => (one_nsmul x).symm⟩
  | zero => exact ⟨0, fun x => (zero_nsmul x).symm⟩
  | add s t ihs iht =>
    obtain ⟨m, hm⟩ := ihs
    obtain ⟨n, hn⟩ := iht
    exact ⟨m + n, fun x => by
      rw [gv_eval, hm x, hn x, ← add_nsmul]⟩
  | sup s t ihs iht =>
    obtain ⟨m, hm⟩ := ihs
    obtain ⟨n, hn⟩ := iht
    exact ⟨max m n, fun x => by
      rw [gv_eval, hm x, hn x, gv_nsmul_sup]⟩

/-- 条件 (2) 在 `𝒱` 中成立：倍数 `0` 给恒零项，
正倍数逐点扩张。 -/
theorem gv_term_dichotomy (t : GvTerm) :
    (∀ x : A, gv_eval t x = 0) ∨ ∀ x : A, x ≤ gv_eval t x := by
  obtain ⟨n, hn⟩ := gv_term_classify (A := A) t
  cases n with
  | zero =>
    left
    intro x
    rw [hn x, zero_nsmul]
  | succ n =>
    right
    intro x
    rw [hn x]
    calc x = 1 • x := (one_nsmul x).symm
      _ ≤ (n + 1) • x := nsmul_le_nsmul (Nat.le_add_left 1 n) x

/-- 条件 (1) 在 `𝒱` 中的一元项形式：`t(0) = 0`。 -/
theorem gv_eval_zero (t : GvTerm) : gv_eval t (0 : A) = 0 := by
  obtain ⟨n, hn⟩ := gv_term_classify (A := A) t
  rw [hn 0, nsmul_zero]

/-- 条件 (1) 后半在 `𝒱` 中成立：`⟨0⟩ = {0}`。 -/
theorem gv_gen_zero_V : gv_gen gv_eval (0 : A) = {0} :=
  gv_gen_zero .var gv_eval_zero

/-- `n` 倍项：`n` 个变量之和（`0` 倍为常元 `0`）。 -/
def gv_termPow : ℕ → GvTerm
  | 0 => .zero
  | n + 1 => .add .var (gv_termPow n)

theorem gv_eval_termPow (n : ℕ) (x : A) :
    gv_eval (gv_termPow n) x = n • x := by
  induction n with
  | zero => simp [gv_termPow, gv_eval]
  | succ n ih =>
    rw [gv_termPow, gv_eval, ih]
    show x + n • x = (n + 1) • x
    rw [succ_nsmul, add_comm]

/-- 项定义的单生成子代数与主反例的自然数倍集合一致。 -/
theorem gv_gen_eq_gen (a : A) : gv_gen gv_eval a = gen a := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := gv_term_classify (A := A) t
    exact ⟨n, hn a⟩
  · rintro ⟨n, rfl⟩
    exact ⟨gv_termPow n, gv_eval_termPow n a⟩

/-- 一般障碍定理适用于 `𝒱`：由项分类验证两条假设后，
`a ↦ ⟨a⟩`（项定义版）单射。 -/
theorem gv_gen_injective_V :
    Function.Injective (gv_gen (gv_eval : GvTerm → A → A)) :=
  gv_gen_injective (idT := .var) (fun _ => rfl) gv_eval_zero
    gv_term_dichotomy

/-- `𝒱` 非 gappy 的代数内容，经一般障碍定理得到：
单生成子代数至多可数个则代数至多可数。 -/
theorem gv_countable_V
    (h : (Set.range (gv_gen (gv_eval : GvTerm → A → A))).Countable) :
    Countable A :=
  gv_countable_of_countable_gen (idT := .var) (fun _ => rfl)
    gv_eval_zero gv_term_dichotomy h

end Concrete

end GappyVarieties
