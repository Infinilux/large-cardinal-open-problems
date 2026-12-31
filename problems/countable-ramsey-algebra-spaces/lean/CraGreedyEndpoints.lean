import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-!
# 贪心端点引理（countable-ramsey-algebra-spaces，原文 Lemma 1）

形式化范围：原文 §1 的 Lemma 1，即无限序列 `b ≤ a` 当且仅当每个有限
前缀 `b↾n` 都是某个有限前缀 `a↾m` 的有限约化。

编码：orderly term 本身不展开。`T l x` 表示有限输入块 `l`（按次序的
有限子序列）经某个 orderly term 得到输出 `x`；原文证明只用块的相继性
与末端指标，不用运算集的有限性或可数性，故 `T` 取任意此类关系是最弱
强度。文末给出恒等运算的实例 `cra_idT` 及自反性，说明接口非虚空。

贪心路线与原文一致：第 `k` 步取所有表示中第 `k` 块末端指标的最小可能
值 `e k`。原文归纳不变式「已选块末端不晚于任一表示的对应块末端」在此
即最小性 `e k ≤ e' k`（`cra_greedy` 的第二分量）；由此下一块在任一
表示中都位于已选块之后，可换成最小末端的块，递归进行。

未做：orderly term 的句法与有序代入、传递性、§2 同时分裂、§3
Ellentuck 公理验证、§4 主定理与推论。
-/

namespace Cra

variable {α : Type*} {T : List α → α → Prop} {a b : ℕ → α}

/-- 块见证：`x` 由 `a` 在 `[i, j]` 内的有限非空子序列经 orderly term
得到，且最后输入指标恰为 `j`（`j ∈ l` 且各指标 `≤ j`）。 -/
def cra_blk (T : List α → α → Prop) (a : ℕ → α) (x : α) (i j : ℕ) : Prop :=
  ∃ l : List ℕ, l.Pairwise (· < ·) ∧ j ∈ l ∧
    (∀ k ∈ l, i ≤ k ∧ k ≤ j) ∧ T (l.map a) x

/-- 第 `k` 块的起始下界：首块从 `0` 起，其后紧接上一块末端。 -/
def cra_st (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => e k + 1

/-- 有限约化 `b↾n ≤_fin a↾m`：前 `n` 个输出由相继块见证，末端均 `< m`。 -/
def cra_fin (T : List α → α → Prop) (a b : ℕ → α) (n m : ℕ) : Prop :=
  ∃ e : ℕ → ℕ, (∀ k < n, cra_blk T a (b k) (cra_st e k) (e k)) ∧
    ∀ k < n, e k < m

/-- 无限约化 `b ≤ a`：每个输出由相继块见证，`e k` 为第 `k` 块末端。 -/
def cra_red (T : List α → α → Prop) (a b : ℕ → α) : Prop :=
  ∃ e : ℕ → ℕ, ∀ k, cra_blk T a (b k) (cra_st e k) (e k)

/-- 块的起始下界不超过末端。 -/
theorem cra_blk_le {x : α} {i j : ℕ} (h : cra_blk T a x i j) : i ≤ j := by
  obtain ⟨l, -, hj, hb, -⟩ := h
  exact (hb j hj).1

/-- 起始下界可放宽：块位于更晚的下界之后，也位于更早的下界之后。 -/
theorem cra_blk_mono {x : α} {i i' j : ℕ} (hi : i' ≤ i)
    (h : cra_blk T a x i j) : cra_blk T a x i' j := by
  obtain ⟨l, hp, hj, hb, hT⟩ := h
  exact ⟨l, hp, hj, fun k hk => ⟨le_trans hi (hb k hk).1, (hb k hk).2⟩, hT⟩

/-- 相继块的末端单调：后块起始于前块末端之后，故末端严格递增，
特别地 `i ≤ k` 时 `e i ≤ e k`。 -/
theorem cra_end_le {e : ℕ → ℕ} {n i k : ℕ}
    (h : ∀ t < n, cra_blk T a (b t) (cra_st e t) (e t))
    (hik : i ≤ k) (hk : k < n) : e i ≤ e k := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact le_rfl
  | succ k ih =>
    rcases (by omega : i = k + 1 ∨ i ≤ k) with rfl | hik'
    · exact le_rfl
    · have h1 : e i ≤ e k := ih hik' (by omega)
      have h2 : e k + 1 ≤ e (k + 1) := cra_blk_le (h (k + 1) hk)
      omega

/-- 正向：无限约化限制到有限前缀。取 `m` 为第 `n-1` 块末端加一，
由末端单调性前 `n` 块末端均 `< m`。 -/
theorem cra_fin_of_red (h : cra_red T a b) (n : ℕ) :
    ∃ m, cra_fin T a b n m := by
  obtain ⟨e, he⟩ := h
  cases n with
  | zero => exact ⟨0, e, fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n =>
    refine ⟨e n + 1, e, fun k _ => he k, fun k hk => ?_⟩
    have := cra_end_le (n := n + 1) (fun t _ => he t) (by omega : k ≤ n)
      (Nat.lt_succ_self n)
    omega

/-- 贪心构造（原文反向证明）：假设每个有限前缀可约化，则逐块取最小
可能末端 `e k`，得到无限约化，且 `e k` 不晚于任一表示的第 `k` 块
末端（原文归纳不变式）。 -/
theorem cra_greedy (H : ∀ n, ∃ m, cra_fin T a b n m) :
    ∃ e : ℕ → ℕ, (∀ k, cra_blk T a (b k) (cra_st e k) (e k)) ∧
      ∀ k e', (∀ t ≤ k, cra_blk T a (b t) (cra_st e' t) (e' t)) →
        e k ≤ e' k := by
  classical
  -- 每步的最小可能末端存在：由假设取表示，末端集合非空。
  have key : ∀ k, ∃ j, cra_fin T a b (k + 1) (j + 1) ∧
      ∀ j' < j, ¬ cra_fin T a b (k + 1) (j' + 1) := by
    intro k
    obtain ⟨m, e', he', hm⟩ := H (k + 1)
    have hex : ∃ j, cra_fin T a b (k + 1) (j + 1) :=
      ⟨e' k, e', he', fun t ht => by
        have := cra_end_le he' (by omega : t ≤ k) (Nat.lt_succ_self k)
        omega⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j' hj' => Nat.find_min hex hj'⟩
  choose e he_fin he_min using key
  -- 最小性推出不变式：任一表示的第 k 块末端都是候选，故不小于 e k。
  have hleast : ∀ k e', (∀ t ≤ k, cra_blk T a (b t) (cra_st e' t) (e' t)) →
      e k ≤ e' k := by
    intro k e' he'
    by_contra hlt
    push Not at hlt
    exact he_min k (e' k) hlt ⟨e', fun t ht => he' t (by omega), fun t ht => by
      have := cra_end_le (n := k + 1) (fun s hs => he' s (by omega))
        (by omega : t ≤ k) (Nat.lt_succ_self k)
      omega⟩
  refine ⟨e, fun k => ?_, hleast⟩
  -- 取达到 e k 的表示：其第 k 块末端恰为 e k，否则与最小性矛盾；
  -- 其起始下界不早于贪心下界（前一步最小性），放宽下界即得贪心块。
  obtain ⟨e', he', hm⟩ := he_fin k
  have hkk : e' k = e k := by
    have hle : e' k ≤ e k := by
      have := hm k (Nat.lt_succ_self k); omega
    have hge : e k ≤ e' k := hleast k e' (fun t ht => he' t (by omega))
    omega
  have hst : cra_st e k ≤ cra_st e' k := by
    cases k with
    | zero => exact le_rfl
    | succ k =>
      have hle : e k ≤ e' k :=
        hleast k e' (fun t ht => he' t (by omega))
      show e k + 1 ≤ e' k + 1
      omega
  have hblk := he' k (Nat.lt_succ_self k)
  rw [hkk] at hblk
  exact cra_blk_mono hst hblk

/-- 原文 Lemma 1（贪心端点）：`b ≤ a` 当且仅当每个有限前缀
`b↾n ≤_fin a↾m` 对某个 `m` 成立。 -/
theorem cra_red_iff_fin :
    cra_red T a b ↔ ∀ n, ∃ m, cra_fin T a b n m :=
  ⟨fun h n => cra_fin_of_red h n,
   fun H => by obtain ⟨e, he, -⟩ := cra_greedy H; exact ⟨e, he⟩⟩

/-- 恒等运算实例：单点块 `[x]` 输出 `x`。 -/
def cra_idT : List α → α → Prop := fun l x => l = [x]

/-- 恒等实例下约化自反：每块取单点 `[k]`，说明接口非虚空。 -/
theorem cra_red_refl_id : cra_red (cra_idT) a a := by
  refine ⟨id, fun k => ⟨[k], by simp, by simp, fun t ht => ?_, by simp [cra_idT]⟩⟩
  simp at ht
  subst ht
  constructor
  · cases t with
    | zero => exact Nat.zero_le _
    | succ t => exact le_rfl
  · exact le_rfl

end Cra
