import Mathlib.Order.PiLex
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sum.Order
import Mathlib.Data.Set.Countable
import Mathlib.Tactic
/-!
# universal Aronszajn line 强满射：整题形式化
原文 `PaperProof.md` 主定理：若 `C` 短、开强满射、无端点，则
`η_C`（有限支撑序列的字典序）开强满射。§2 两条分配引理与 §3
锚定有限词递归全部形式化，不省略、不把核心结论留作假设。
编码说明：
* 「短」按原文 §2 首段的等价刻画编码：每个非空子序有可数共尾集与
  可数共初始集（原文由不含 `ω₁` 及其逆推出此性质，证明中实际用的
  正是这一条）。
* 「开强满射」：每个非空子序都是其单调满射像且每条纤维无首末元。
* `L = C* + {0} + C` 编码为 `Cᵒᵈ ⊕ₗ (Unit ⊕ₗ C)`；
  `η_C` 为 `Lex (ℕ → L)` 中最终为零的序列子类型。
* §1、§4 中 MA_{ℵ₁}／PFA 下 Countryman 线与 Moore 普适性是引用
  外部定理，不在形式化范围内；形式化的是原文证明的初等主定理本身。
* 递归状态用 `Classical.choose` 取分配数据，故相关定义标
  `noncomputable def`；不引入任何 noncomputable 实例（字典序线性序
  实例为 Mathlib 自带）。
-/
open Set Function
/-- 短序：每个非空子集有可数共尾子集与可数共初始子集。 -/
def ua_short (α : Type*) [LinearOrder α] : Prop := ∀ s : Set α, s.Nonempty →
    (∃ t ⊆ s, t.Countable ∧ ∀ x ∈ s, ∃ y ∈ t, x ≤ y) ∧
    (∃ t ⊆ s, t.Countable ∧ ∀ x ∈ s, ∃ y ∈ t, y ≤ x)
/-- 开强满射：每个非空子序是单调满射像，纤维无首末元。 -/
def ua_open (α : Type*) [LinearOrder α] : Prop :=
  ∀ s : Set α, s.Nonempty → ∃ F : α → α, Monotone F ∧ (∀ x, F x ∈ s) ∧ (∀ z ∈ s, ∃ x, F x = z) ∧
    ∀ x, (∃ y, F y = F x ∧ y < x) ∧ (∃ y, F y = F x ∧ x < y)
/-- 短性在取逆序下保持。 -/
theorem ua_short_dual {α : Type*} [LinearOrder α] (h : ua_short α) : ua_short αᵒᵈ := by
  intro s hs
  obtain ⟨⟨t, hts, ht, hcof⟩, ⟨u, hus, hu, hcoin⟩⟩ := h (OrderDual.ofDual '' s)
    (hs.image _)
  constructor
  · refine ⟨OrderDual.toDual '' u, ?_, hu.image _, ?_⟩
    · rintro x ⟨y, hy, rfl⟩
      obtain ⟨x', hx', hxx'⟩ := hus hy
      rw [← hxx']
      exact hx'
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := hcoin (OrderDual.ofDual x) ⟨x, hx, rfl⟩
      exact ⟨OrderDual.toDual y, ⟨y, hy, rfl⟩, hyx⟩
  · refine ⟨OrderDual.toDual '' t, ?_, ht.image _, ?_⟩
    · rintro x ⟨y, hy, rfl⟩
      obtain ⟨x', hx', hxx'⟩ := hts hy
      rw [← hxx']
      exact hx'
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hcof (OrderDual.ofDual x) ⟨x, hx, rfl⟩
      exact ⟨OrderDual.toDual y, ⟨y, hy, rfl⟩, hxy⟩
/-- 短序的字典序乘积是短的（原文 §2：有限字典序积保持短性）。 -/
theorem ua_short_prod {α β : Type*} [LinearOrder α] [LinearOrder β]
    (hα : ua_short α) (hβ : ua_short β) : ua_short (α ×ₗ β) := by
  intro s hs
  constructor
  · -- 投影的共尾集上逐纤维取共尾集
    by_cases hP : {a | ∃ b, (a, b) ∈ s}.Nonempty
    · obtain ⟨D, hDP, hD, hDcof⟩ := (hα _ hP).1
      have key : ∀ a, ∃ t ⊆ {b | (a, b) ∈ s}, t.Countable ∧
          (∀ b, (a, b) ∈ s → ∃ b' ∈ t, b ≤ b') := by
        intro a
        by_cases ha : {b | (a, b) ∈ s}.Nonempty
        · obtain ⟨t, ht, htc, htcof⟩ := (hβ _ ha).1
          exact ⟨t, ht, htc, htcof⟩
        · exact ⟨∅, empty_subset _, countable_empty, fun b hb => absurd ⟨b, hb⟩ ha⟩
      choose! t ht_sub ht_count ht_cof using key
      refine ⟨⋃ a ∈ D, (fun b => (a, b)) '' t a, ?_, ?_, ?_⟩
      · rintro ⟨a, b⟩ h
        obtain ⟨a', ha'D, ⟨b', hb', hEq⟩⟩ := mem_iUnion₂.1 h
        obtain ⟨rfl, rfl⟩ : a' = a ∧ b' = b := by
          injection hEq with h1 h2
          exact ⟨h1, h2⟩
        exact ht_sub a' hb'
      · exact hD.biUnion fun a _ => (ht_count a).image _
      · rintro ⟨a, b⟩ hab
        obtain ⟨d, hdD, had⟩ := hDcof a ⟨b, hab⟩
        rcases had.lt_or_eq with hlt | rfl
        · -- d > a：d 纤维中任一元即在上方
          obtain ⟨b₀, hb₀⟩ := hDP hdD
          obtain ⟨b', hb', -⟩ := ht_cof d b₀ hb₀
          exact ⟨(d, b'), mem_biUnion hdD ⟨b', hb', rfl⟩, Prod.Lex.le_iff.2 (Or.inl hlt)⟩
        · obtain ⟨b', hb', hbb'⟩ := ht_cof a b hab
          exact ⟨(a, b'), mem_biUnion hdD ⟨b', hb', rfl⟩, Prod.Lex.le_iff.2 (Or.inr ⟨rfl, hbb'⟩)⟩
    · obtain ⟨⟨a, b⟩, hab⟩ := hs
      exact absurd ⟨a, b, hab⟩ hP
  · by_cases hP : {a | ∃ b, (a, b) ∈ s}.Nonempty
    · obtain ⟨D, hDP, hD, hDcoin⟩ := (hα _ hP).2
      have key : ∀ a, ∃ t ⊆ {b | (a, b) ∈ s}, t.Countable ∧
          (∀ b, (a, b) ∈ s → ∃ b' ∈ t, b' ≤ b) := by
        intro a
        by_cases ha : {b | (a, b) ∈ s}.Nonempty
        · obtain ⟨t, ht, htc, htcoin⟩ := (hβ _ ha).2
          exact ⟨t, ht, htc, htcoin⟩
        · exact ⟨∅, empty_subset _, countable_empty, fun b hb => absurd ⟨b, hb⟩ ha⟩
      choose! t ht_sub ht_count ht_coin using key
      refine ⟨⋃ a ∈ D, (fun b => (a, b)) '' t a, ?_, ?_, ?_⟩
      · rintro ⟨a, b⟩ h
        obtain ⟨a', ha'D, ⟨b', hb', hEq⟩⟩ := mem_iUnion₂.1 h
        obtain ⟨rfl, rfl⟩ : a' = a ∧ b' = b := by
          injection hEq with h1 h2
          exact ⟨h1, h2⟩
        exact ht_sub a' hb'
      · exact hD.biUnion fun a _ => (ht_count a).image _
      · rintro ⟨a, b⟩ hab
        obtain ⟨d, hdD, hda⟩ := hDcoin a ⟨b, hab⟩
        rcases hda.lt_or_eq with hlt | rfl
        · obtain ⟨b₀, hb₀⟩ := hDP hdD
          obtain ⟨b', hb', -⟩ := ht_coin d b₀ hb₀
          exact ⟨(d, b'), mem_biUnion hdD ⟨b', hb', rfl⟩, Prod.Lex.le_iff.2 (Or.inl hlt)⟩
        · obtain ⟨b', hb', hb'b⟩ := ht_coin d b hab
          exact ⟨(d, b'), mem_biUnion hdD ⟨b', hb', rfl⟩, Prod.Lex.le_iff.2 (Or.inr ⟨rfl, hb'b⟩)⟩
    · obtain ⟨⟨a, b⟩, hab⟩ := hs
      exact absurd ⟨a, b, hab⟩ hP
/-- 可数序是短的。 -/
theorem ua_short_countable {α : Type*} [LinearOrder α] [Countable α] : ua_short α := by
  intro s hs
  have hsc : s.Countable := countable_univ.mono (subset_univ s)
  exact ⟨⟨s, Subset.rfl, hsc, fun x hx => ⟨x, hx, le_rfl⟩⟩,
    ⟨s, Subset.rfl, hsc, fun x hx => ⟨x, hx, le_rfl⟩⟩⟩
/-- 短序的非空子集有单调的 ℤ 指标共初始共尾序列。 -/
theorem ua_exists_seq {α : Type*} [LinearOrder α] (hα : ua_short α)
    {s : Set α} (hs : s.Nonempty) :
    ∃ i : ℤ → α, Monotone i ∧ (∀ j, i j ∈ s) ∧
      (∀ x ∈ s, ∃ j, i j ≤ x) ∧ (∀ x ∈ s, ∃ j, x ≤ i j) := by
  obtain ⟨⟨t, hts, ht, hcof⟩, ⟨u, hus, hu, hcoin⟩⟩ := hα s hs
  -- 共尾可数集枚举后取前缀最大值
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy, -⟩ := hcof x hx
    exact ⟨y, hy⟩
  have hune : u.Nonempty := by
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy, -⟩ := hcoin x hx
    exact ⟨y, hy⟩
  obtain ⟨f, hf⟩ := ht.exists_surjective htne
  obtain ⟨g, hg⟩ := hu.exists_surjective hune
  -- a n = max (f 0) … (f n)（在 s 内），单调共尾
  let a : ℕ → α := fun n => Nat.rec (motive := fun _ => α) (f 0).1
    (fun k ih => max ih (f (k + 1)).1) n
  have ha_succ : ∀ n, a (n + 1) = max (a n) (f (n + 1)).1 := fun n => rfl
  have ha_mem : ∀ n, a n ∈ s := by
    intro n
    induction n with
    | zero => exact hts (f 0).2
    | succ k ih =>
      rw [ha_succ]
      rcases max_choice (a k) (f (k + 1)).1 with h | h <;> rw [h]
      · exact ih
      · exact hts (f (k + 1)).2
  have ha_mono : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    rw [ha_succ]
    exact le_max_left _ _
  have ha_ge : ∀ n, (f n).1 ≤ a n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k =>
      rw [ha_succ]
      exact le_max_right _ _
  have ha_cof : ∀ x ∈ s, ∃ n, x ≤ a n := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcof x hx
    obtain ⟨n, hn⟩ := hf ⟨y, hy⟩
    refine ⟨n, hxy.trans ?_⟩
    have : (f n).1 = y := by rw [hn]
    rw [← this]
    exact ha_ge n
  -- b n = min (g 0) … (g n)，反单调共初始
  let b : ℕ → α := fun n => Nat.rec (motive := fun _ => α) (g 0).1
    (fun k ih => min ih (g (k + 1)).1) n
  have hb_succ : ∀ n, b (n + 1) = min (b n) (g (n + 1)).1 := fun n => rfl
  have hb_mem : ∀ n, b n ∈ s := by
    intro n
    induction n with
    | zero => exact hus (g 0).2
    | succ k ih =>
      rw [hb_succ]
      rcases min_choice (b k) (g (k + 1)).1 with h | h <;> rw [h]
      · exact ih
      · exact hus (g (k + 1)).2
  have hb_anti : Antitone b := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hb_succ]
    exact min_le_left _ _
  have hb_le : ∀ n, b n ≤ (g n).1 := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k =>
      rw [hb_succ]
      exact min_le_right _ _
  have hb_coin : ∀ x ∈ s, ∃ n, b n ≤ x := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hcoin x hx
    obtain ⟨n, hn⟩ := hg ⟨y, hy⟩
    refine ⟨n, ?_⟩
    have : (g n).1 = y := by rw [hn]
    rw [← this] at hyx
    exact (hb_le n).trans hyx
  -- 以 x₀ 为枢纽拼成 ℤ 序列
  obtain ⟨x₀, hx₀⟩ := hs
  let i : ℤ → α := fun j => match j with
    | Int.ofNat n => max x₀ (a n)
    | Int.negSucc n => min x₀ (b n)
  refine ⟨i, ?_, ?_, ?_, ?_⟩
  · intro j j' hjj
    cases j with
    | ofNat n =>
      cases j' with
      | ofNat m =>
        have : n ≤ m := by have h' : (n : ℤ) ≤ (m : ℤ) := hjj; omega
        exact max_le_max le_rfl (ha_mono this)
      | negSucc m => exfalso; have h0 : (0 : ℤ) ≤ Int.ofNat n := Int.natCast_nonneg n; omega
    | negSucc n =>
      cases j' with
      | ofNat m =>
        exact (min_le_left _ _).trans (le_max_left _ _)
      | negSucc m =>
        have : m ≤ n := by omega
        exact min_le_min le_rfl (hb_anti this)
  · intro j
    cases j with
    | ofNat n =>
      show max x₀ (a n) ∈ s
      rcases max_choice x₀ (a n) with h | h <;> rw [h]
      · exact hx₀
      · exact ha_mem n
    | negSucc n =>
      show min x₀ (b n) ∈ s
      rcases min_choice x₀ (b n) with h | h <;> rw [h]
      · exact hx₀
      · exact hb_mem n
  · intro x hx
    obtain ⟨n, hn⟩ := hb_coin x hx
    exact ⟨Int.negSucc n, (min_le_right _ _).trans hn⟩
  · intro x hx
    obtain ⟨n, hn⟩ := ha_cof x hx
    exact ⟨Int.ofNat n, hn.trans (le_max_right _ _)⟩
/-- 无端点的短序子集有严格单调的 ℤ 指标共初始共尾序列。 -/
theorem ua_exists_strict_seq {α : Type*} [LinearOrder α] (hα : ua_short α)
    {s : Set α} (hs : s.Nonempty)
    (hmin : ∀ x ∈ s, ∃ y ∈ s, y < x) (hmax : ∀ x ∈ s, ∃ y ∈ s, x < y) :
    ∃ i : ℤ → α, StrictMono i ∧ (∀ j, i j ∈ s) ∧
      (∀ x ∈ s, ∃ j, i j ≤ x) ∧ (∀ x ∈ s, ∃ j, x ≤ i j) := by
  obtain ⟨i₀, hi₀mono, hi₀mem, hi₀coin, hi₀cof⟩ := ua_exists_seq hα hs
  obtain ⟨x₀, hx₀⟩ := hs
  -- 在每个 i₀ n 之上严格递增地取点（无最大值）；在子类型 s 上递归
  have hmem_max : ∀ p : s, ∀ n : ℕ, max p.1 (max x₀ (i₀ (n : ℤ))) ∈ s := by
    intro p n
    rcases max_choice p.1 (max x₀ (i₀ (n : ℤ))) with h | h <;> rw [h]
    · exact p.2
    · rcases max_choice x₀ (i₀ (n : ℤ)) with h' | h' <;> rw [h']
      · exact hx₀
      · exact hi₀mem _
  have key : ∀ p : s, ∀ n : ℕ, ∃ y : s, max p.1 (max x₀ (i₀ (n : ℤ))) < y.1 := by
    intro p n
    obtain ⟨y, hy, hlt⟩ := hmax _ (hmem_max p n)
    exact ⟨⟨y, hy⟩, hlt⟩
  choose! nxt hnxt using key
  let a' : ℕ → s := fun n => Nat.rec (motive := fun _ => s)
    (nxt ⟨x₀, hx₀⟩ 0) (fun k ih => nxt ih (k + 1)) n
  let a : ℕ → α := fun n => (a' n).1
  have ha_mem : ∀ n, a n ∈ s := fun n => (a' n).2
  have ha_succ : ∀ n, a (n + 1) = (nxt (a' n) (n + 1)).1 := fun n => rfl
  have ha_gt : ∀ n : ℕ, max x₀ (i₀ (n : ℤ)) < a n := by
    intro n
    cases n with
    | zero =>
      show max x₀ (i₀ (0 : ℤ)) < (nxt ⟨x₀, hx₀⟩ 0).1
      exact (max_le_max le_rfl (le_max_right _ _)).trans_lt (hnxt ⟨x₀, hx₀⟩ 0)
    | succ k =>
      rw [ha_succ]
      exact (le_max_right _ _).trans_lt (hnxt (a' k) (k + 1))
  have ha_strict : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [ha_succ]
    exact (le_max_left _ _).trans_lt (hnxt (a' n) (n + 1))
  have ha_cof : ∀ x ∈ s, ∃ n, x ≤ a n := by
    intro x hx
    obtain ⟨j, hj⟩ := hi₀cof x hx
    obtain ⟨n, hn⟩ : ∃ n : ℕ, j ≤ (n : ℤ) := ⟨j.toNat, by omega⟩
    refine ⟨n, hj.trans ?_⟩
    have h1 : i₀ j ≤ i₀ (n : ℤ) := hi₀mono hn
    exact h1.trans ((le_max_right _ _).trans (ha_gt n).le)
  -- 对偶地取严格递减共初始序列
  have hmem_min : ∀ p : s, ∀ n : ℕ, min p.1 (min x₀ (i₀ (-(n : ℤ) - 1))) ∈ s := by
    intro p n
    rcases min_choice p.1 (min x₀ (i₀ (-(n : ℤ) - 1))) with h | h <;> rw [h]
    · exact p.2
    · rcases min_choice x₀ (i₀ (-(n : ℤ) - 1)) with h' | h' <;> rw [h']
      · exact hx₀
      · exact hi₀mem _
  have key' : ∀ p : s, ∀ n : ℕ, ∃ y : s, y.1 < min p.1 (min x₀ (i₀ (-(n : ℤ) - 1))) := by
    intro p n
    obtain ⟨y, hy, hlt⟩ := hmin _ (hmem_min p n)
    exact ⟨⟨y, hy⟩, hlt⟩
  choose! prv hprv using key'
  let b' : ℕ → s := fun n => Nat.rec (motive := fun _ => s)
    (prv ⟨x₀, hx₀⟩ 0) (fun k ih => prv ih (k + 1)) n
  let b : ℕ → α := fun n => (b' n).1
  have hb_mem : ∀ n, b n ∈ s := fun n => (b' n).2
  have hb_succ : ∀ n, b (n + 1) = (prv (b' n) (n + 1)).1 := fun n => rfl
  have hb_lt : ∀ n : ℕ, b n < min x₀ (i₀ (-(n : ℤ) - 1)) := by
    intro n
    cases n with
    | zero =>
      show (prv ⟨x₀, hx₀⟩ 0).1 < min x₀ (i₀ (-(0 : ℤ) - 1))
      exact (hprv ⟨x₀, hx₀⟩ 0).trans_le (min_le_min le_rfl (min_le_right _ _))
    | succ k =>
      rw [hb_succ]
      exact (hprv (b' k) (k + 1)).trans_le (min_le_right _ _)
  have hb_anti : StrictAnti b := by
    apply strictAnti_nat_of_succ_lt
    intro n
    rw [hb_succ]
    exact (hprv (b' n) (n + 1)).trans_le (min_le_left _ _)
  have hb_coin : ∀ x ∈ s, ∃ n, b n ≤ x := by
    intro x hx
    obtain ⟨j, hj⟩ := hi₀coin x hx
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -(n : ℤ) - 1 ≤ j := ⟨(-j).toNat, by omega⟩
    refine ⟨n, ?_⟩
    have h1 : i₀ (-(n : ℤ) - 1) ≤ i₀ j := hi₀mono hn
    exact ((hb_lt n).le.trans (min_le_right _ _)).trans (h1.trans hj)
  let i : ℤ → α := fun j => match j with
    | Int.ofNat n => a n
    | Int.negSucc n => b n
  refine ⟨i, ?_, ?_, ?_, ?_⟩
  · intro j j' hjj
    cases j with
    | ofNat n =>
      cases j' with
      | ofNat m =>
        have : n < m := by have h' : (n : ℤ) < (m : ℤ) := hjj; omega
        exact ha_strict this
      | negSucc m => exfalso; have h0 : (0 : ℤ) ≤ Int.ofNat n := Int.natCast_nonneg n; omega
    | negSucc n =>
      cases j' with
      | ofNat m =>
        refine lt_trans (lt_of_lt_of_le (hb_lt n) (min_le_left _ _)) ?_
        exact (le_max_left _ _).trans_lt (ha_gt m)
      | negSucc m =>
        have : m < n := by omega
        exact hb_anti this
  · intro j
    cases j with
    | ofNat n => exact ha_mem n
    | negSucc n => exact hb_mem n
  · intro x hx
    obtain ⟨n, hn⟩ := hb_coin x hx
    exact ⟨Int.negSucc n, hn⟩
  · intro x hx
    obtain ⟨n, hn⟩ := ha_cof x hx
    exact ⟨Int.ofNat n, hn⟩
/-- 分配引理 A（序列版）：给定指标与目标的共初始共尾序列，
把目标 `T` 按序分配给指标集 `I` 的每个元：像中元取缝合区间之并，
间隙元取缝合常值。分配集非空、含于 `T`、随指标单调、覆盖 `T`。
原文的 active 拷贝与常值缝合片在此统一为分配集（单点集即常值片）。 -/
theorem ua_alloc_of_seq {α β : Type*} [LinearOrder α] [LinearOrder β]
    {I : Set α} {T : Set β} {i : ℤ → α} {c : ℤ → β}
    (hi_mono : Monotone i) (hi_mem : ∀ j, i j ∈ I)
    (hi_coin : ∀ x ∈ I, ∃ j, i j ≤ x) (hi_cof : ∀ x ∈ I, ∃ j, x ≤ i j)
    (hc_mono : Monotone c) (hc_mem : ∀ j, c j ∈ T)
    (hc_coin : ∀ x ∈ T, ∃ j, c j ≤ x) (hc_cof : ∀ x ∈ T, ∃ j, x ≤ c j) :
    ∃ A : α → Set β, (∀ i ∈ I, (A i).Nonempty ∧ A i ⊆ T) ∧
      (∀ i ∈ I, ∀ i' ∈ I, i < i' → ∀ a ∈ A i, ∀ b ∈ A i', a ≤ b) ∧ (∀ z ∈ T, ∃ i ∈ I, z ∈ A i) ∧
      (∀ x ∈ I, ∀ j, i j = x → A x = ⋃ j ∈ {j | i j = x}, (Set.Icc (c (j - 1)) (c j) ∩ T)) ∧
      (∀ x ∈ I, (∀ j, i j ≠ x) → ∃ j, i j < x ∧ x < i (j + 1) ∧ A x = {c j}) := by
  classical
  -- 间隙指标：x 不在 i 的像中时，取最大的 j 使 i j < x
  have gap : ∀ x ∈ I, (∀ j, i j ≠ x) → ∃ j, i j < x ∧ x < i (j + 1) := by
    intro x hx hne
    obtain ⟨j₁, hj₁⟩ := hi_coin x hx
    have hj₁' : i j₁ < x := lt_of_le_of_ne hj₁ (hne j₁)
    obtain ⟨j₂, hj₂⟩ := hi_cof x hx
    have hj₂' : x < i j₂ := lt_of_le_of_ne hj₂ (Ne.symm (hne j₂))
    obtain ⟨j, hjS, hjmax⟩ := Int.exists_greatest_of_bdd
      (P := fun j => i j < x) ⟨j₂, fun j hj => le_of_not_gt fun h =>
        absurd (hj₂'.trans_le (hi_mono h.le)) (not_lt_of_gt hj)⟩ ⟨j₁, hj₁'⟩
    refine ⟨j, hjS, ?_⟩
    have h1 : ¬ i (j + 1) < x := fun h => by
      have := hjmax _ h
      omega
    exact lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm (hne (j + 1)))
  -- 分配：像中元取其全部指标区间的并，间隙元取缝合常值
  let A : α → Set β := fun x =>
    if h : ∃ j, i j = x then
      ⋃ j ∈ {j | i j = x}, (Set.Icc (c (j - 1)) (c j) ∩ T)
    else if hx : x ∈ I then {c (Classical.choose (gap x hx (fun j hj => h ⟨j, hj⟩)))}
    else T
  have hA_active : ∀ {x j}, i j = x →
      A x = ⋃ j ∈ {j | i j = x}, (Set.Icc (c (j - 1)) (c j) ∩ T) := by
    intro x j hj
    show (if h : ∃ j, i j = x then ⋃ j ∈ {j | i j = x}, (Set.Icc (c (j - 1)) (c j) ∩ T) else _) = _
    rw [dif_pos ⟨j, hj⟩]
  have hA_gap : ∀ {x}, x ∈ I → (∀ j, i j ≠ x) → ∃ j, i j < x ∧ x < i (j + 1) ∧ A x = {c j} := by
    intro x hx hne
    have h : ¬ ∃ j, i j = x := fun ⟨j, hj⟩ => hne j hj
    refine ⟨Classical.choose (gap x hx hne), (Classical.choose_spec (gap x hx hne)).1,
      (Classical.choose_spec (gap x hx hne)).2, ?_⟩
    show (if h' : ∃ j, i j = x then _ else if hx' : x ∈ I then _ else _) = _
    rw [dif_neg h, dif_pos hx]
  refine ⟨A, ?_, ?_, ?_, fun x _ j hj => hA_active hj, fun x hx hne => hA_gap hx hne⟩
  · intro x hx
    by_cases h : ∃ j, i j = x
    · obtain ⟨j, hj⟩ := h
      rw [hA_active hj]
      constructor
      · exact ⟨c j, mem_biUnion hj ⟨⟨hc_mono (by omega), le_rfl⟩, hc_mem j⟩⟩
      · exact iUnion₂_subset fun _ _ => inter_subset_right
    · push_neg at h
      obtain ⟨j, -, -, hAj⟩ := hA_gap hx h
      rw [hAj]
      exact ⟨⟨c j, rfl⟩, singleton_subset_iff.2 (hc_mem j)⟩
  · intro x hx x' hx' hxx' a ha b hb
    by_cases h : ∃ j, i j = x
    · obtain ⟨j, hj⟩ := h
      rw [hA_active hj] at ha
      obtain ⟨j₁, hj₁x, ha₁⟩ := mem_iUnion₂.1 ha
      by_cases h' : ∃ j, i j = x'
      · obtain ⟨j', hj'⟩ := h'
        rw [hA_active hj'] at hb
        obtain ⟨j₂, hj₂x, hb₂⟩ := mem_iUnion₂.1 hb
        have hjj : j₁ < j₂ := by
          by_contra hc
          push_neg at hc
          have : x' ≤ x := by
            rw [← hj₂x, ← hj₁x]
            exact hi_mono hc
          exact absurd hxx' (not_lt_of_ge this)
        exact ha₁.1.2.trans ((hc_mono (by omega : j₁ ≤ j₂ - 1)).trans hb₂.1.1)
      · push_neg at h'
        obtain ⟨j₂, hj₂lt, hj₂gt, hAx'⟩ := hA_gap hx' h'
        rw [hAx'] at hb
        obtain rfl : b = c j₂ := hb
        have hjj : j₁ ≤ j₂ := by
          by_contra hc
          push_neg at hc
          have : i (j₂ + 1) ≤ x := by
            rw [← hj₁x]
            exact hi_mono (by omega)
          exact absurd (hxx'.trans hj₂gt) (not_lt_of_ge this)
        exact ha₁.1.2.trans (hc_mono hjj)
    · push_neg at h
      obtain ⟨j₁, hj₁lt, hj₁gt, hAx⟩ := hA_gap hx h
      rw [hAx] at ha
      obtain rfl : a = c j₁ := ha
      by_cases h' : ∃ j, i j = x'
      · obtain ⟨j', hj'⟩ := h'
        rw [hA_active hj'] at hb
        obtain ⟨j₂, hj₂x, hb₂⟩ := mem_iUnion₂.1 hb
        have hjj : j₁ < j₂ := by
          by_contra hc
          push_neg at hc
          have : x' ≤ i j₁ := by
            rw [← hj₂x]
            exact hi_mono hc
          exact absurd (hj₁lt.trans hxx') (not_lt_of_ge this)
        exact (hc_mono (by omega : j₁ ≤ j₂ - 1)).trans hb₂.1.1
      · push_neg at h'
        obtain ⟨j₂, hj₂lt, hj₂gt, hAx'⟩ := hA_gap hx' h'
        rw [hAx'] at hb
        obtain rfl : b = c j₂ := hb
        apply hc_mono
        by_contra hc
        push_neg at hc
        have : i (j₂ + 1) ≤ i j₁ := hi_mono (by omega)
        exact absurd (lt_of_lt_of_le hj₂gt this) (not_lt_of_ge (hj₁lt.trans hxx').le)
  · intro z hz
    by_cases h : ∃ j, c j = z
    · obtain ⟨j, hj⟩ := h
      refine ⟨i j, hi_mem j, ?_⟩
      rw [hA_active rfl]
      apply mem_biUnion rfl
      exact ⟨⟨by rw [← hj]; exact hc_mono (by omega), hj.ge⟩, hz⟩
    · push_neg at h
      obtain ⟨j₂, hj₂⟩ := hc_cof z hz
      have hj₂' : z < c j₂ := lt_of_le_of_ne hj₂ (fun he => h j₂ he.symm)
      obtain ⟨j₁, hj₁⟩ := hc_coin z hz
      have hj₁' : c j₁ < z := lt_of_le_of_ne hj₁ (h j₁)
      obtain ⟨j, hjS, hjmin⟩ := Int.exists_least_of_bdd
        (P := fun j => z ≤ c j) ⟨j₁, fun j hj => le_of_not_gt fun h =>
          absurd (hj.trans (hc_mono h.le)) (not_le_of_gt hj₁')⟩ ⟨j₂, hj₂⟩
      refine ⟨i j, hi_mem j, ?_⟩
      rw [hA_active rfl]
      apply mem_biUnion rfl
      refine ⟨⟨?_, hjS⟩, hz⟩
      have h1 : ¬ z ≤ c (j - 1) := fun hc => by
        have := hjmin _ hc
        omega
      exact le_of_not_ge h1
/-- 字母表 `L = C* + {0} + C`。 -/
abbrev ua_L (C : Type*) [LinearOrder C] := Cᵒᵈ ⊕ₗ (Unit ⊕ₗ C)
/-- 负字母。 -/
def ua_neg {C : Type*} [LinearOrder C] (c : C) : ua_L C := Sum.inlₗ (OrderDual.toDual c)
/-- 零字母。 -/
def ua_zero {C : Type*} [LinearOrder C] : ua_L C := Sum.inrₗ (Sum.inlₗ ())
/-- 正字母。 -/
def ua_pos {C : Type*} [LinearOrder C] (c : C) : ua_L C := Sum.inrₗ (Sum.inrₗ c)
theorem ua_neg_lt_zero {C : Type*} [LinearOrder C] (c : C) :
    ua_neg c < ua_zero := Sum.Lex.inl_lt_inr _ _
theorem ua_zero_lt_pos {C : Type*} [LinearOrder C] (c : C) :
    ua_zero < ua_pos c := Sum.Lex.inr_lt_inr_iff.2 (Sum.Lex.inl_lt_inr _ _)
theorem ua_neg_lt_pos {C : Type*} [LinearOrder C] (c d : C) :
    ua_neg c < ua_pos d := (ua_neg_lt_zero c).trans (ua_zero_lt_pos d)
theorem ua_pos_le_pos_iff {C : Type*} [LinearOrder C] {c d : C} :
    ua_pos c ≤ ua_pos d ↔ c ≤ d := by
  simp [ua_pos, Sum.Lex.inr_le_inr_iff]
theorem ua_pos_lt_pos_iff {C : Type*} [LinearOrder C] {c d : C} :
    ua_pos c < ua_pos d ↔ c < d := by
  simp [ua_pos, Sum.Lex.inr_lt_inr_iff]
theorem ua_neg_le_neg_iff {C : Type*} [LinearOrder C] {c d : C} :
    ua_neg c ≤ ua_neg d ↔ d ≤ c := by
  simp [ua_neg, Sum.Lex.inl_le_inl_iff]
theorem ua_neg_lt_neg_iff {C : Type*} [LinearOrder C] {c d : C} :
    ua_neg c < ua_neg d ↔ d < c := by
  simp [ua_neg, Sum.Lex.inl_lt_inl_iff]
/-- 每个字母或负、或零、或正。 -/
theorem ua_L_cases {C : Type*} [LinearOrder C] (l : ua_L C) :
    (∃ c, l = ua_neg c) ∨ l = ua_zero ∨ ∃ c, l = ua_pos c := by
  match l with
  | Sum.inlₗ d => exact Or.inl ⟨OrderDual.ofDual d, rfl⟩
  | Sum.inrₗ (Sum.inlₗ u) => exact Or.inr (Or.inl (by cases u; rfl))
  | Sum.inrₗ (Sum.inrₗ c) => exact Or.inr (Or.inr ⟨c, rfl⟩)
/-- `C` 短则字母表 `L` 短：按负、零、正三部分取共尾/共初始集。 -/
theorem ua_short_L {C : Type*} [LinearOrder C] (hC : ua_short C) :
    ua_short (ua_L C) := by
  intro s hs
  constructor
  · -- 共尾：正部非空时用正部共尾集；否则零或负部
    by_cases hpos : {c | ua_pos c ∈ s}.Nonempty
    · obtain ⟨t, hts, ht, hcof⟩ := (hC _ hpos).1
      refine ⟨ua_pos '' t, ?_, ht.image _, ?_⟩
      · rintro x ⟨c, hc, rfl⟩
        exact hts hc
      · intro x hx
        rcases ua_L_cases x with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
        · obtain ⟨c₀, hc₀⟩ := hpos
          obtain ⟨c', hc', -⟩ := hcof c₀ hc₀
          exact ⟨ua_pos c', ⟨c', hc', rfl⟩, (ua_neg_lt_pos c c').le⟩
        · obtain ⟨c', hc', -⟩ := hcof (Classical.choose hpos) (Classical.choose_spec hpos)
          exact ⟨ua_pos c', ⟨c', hc', rfl⟩, (ua_zero_lt_pos c').le⟩
        · obtain ⟨c', hc', hcc'⟩ := hcof c hx
          exact ⟨ua_pos c', ⟨c', hc', rfl⟩, ua_pos_le_pos_iff.2 hcc'⟩
    · by_cases hzero : ua_zero ∈ s
      · refine ⟨{ua_zero}, singleton_subset_iff.2 hzero, countable_singleton _, ?_⟩
        intro x hx
        refine ⟨ua_zero, rfl, ?_⟩
        rcases ua_L_cases x with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
        · exact (ua_neg_lt_zero c).le
        · exact le_rfl
        · exact absurd ⟨c, hx⟩ hpos
      · have hneg : {c | ua_neg c ∈ s}.Nonempty := by
          obtain ⟨x, hx⟩ := hs
          rcases ua_L_cases x with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
          · exact ⟨c, hx⟩
          · exact absurd hx hzero
          · exact absurd ⟨c, hx⟩ hpos
        obtain ⟨t, hts, ht, hcoin⟩ := (hC _ hneg).2
        refine ⟨ua_neg '' t, ?_, ht.image _, ?_⟩
        · rintro x ⟨c, hc, rfl⟩
          exact hts hc
        · intro x hx
          rcases ua_L_cases x with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
          · obtain ⟨c', hc', hc'c⟩ := hcoin c hx
            exact ⟨ua_neg c', ⟨c', hc', rfl⟩, ua_neg_le_neg_iff.2 hc'c⟩
          · exact absurd hx hzero
          · exact absurd ⟨c, hx⟩ hpos
  · -- 共初始：对偶论证
    by_cases hneg : {c | ua_neg c ∈ s}.Nonempty
    · obtain ⟨t, hts, ht, hcof⟩ := (hC _ hneg).1
      refine ⟨ua_neg '' t, ?_, ht.image _, ?_⟩
      · rintro x ⟨c, hc, rfl⟩
        exact hts hc
      · intro x hx
        rcases ua_L_cases x with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
        · obtain ⟨c', hc', hcc'⟩ := hcof c hx
          exact ⟨ua_neg c', ⟨c', hc', rfl⟩, ua_neg_le_neg_iff.2 hcc'⟩
        · obtain ⟨c', hc', -⟩ := hcof (Classical.choose hneg) (Classical.choose_spec hneg)
          exact ⟨ua_neg c', ⟨c', hc', rfl⟩, (ua_neg_lt_zero c').le⟩
        · obtain ⟨c₀, hc₀⟩ := hneg
          obtain ⟨c', hc', -⟩ := hcof c₀ hc₀
          exact ⟨ua_neg c', ⟨c', hc', rfl⟩, (ua_neg_lt_pos c' c).le⟩
    · by_cases hzero : ua_zero ∈ s
      · refine ⟨{ua_zero}, singleton_subset_iff.2 hzero, countable_singleton _, ?_⟩
        intro x hx
        refine ⟨ua_zero, rfl, ?_⟩
        rcases ua_L_cases x with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
        · exact absurd ⟨c, hx⟩ hneg
        · exact le_rfl
        · exact (ua_zero_lt_pos c).le
      · have hpos : {c | ua_pos c ∈ s}.Nonempty := by
          obtain ⟨x, hx⟩ := hs
          rcases ua_L_cases x with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
          · exact absurd ⟨c, hx⟩ hneg
          · exact absurd hx hzero
          · exact ⟨c, hx⟩
        obtain ⟨t, hts, ht, hcoin⟩ := (hC _ hpos).2
        refine ⟨ua_pos '' t, ?_, ht.image _, ?_⟩
        · rintro x ⟨c, hc, rfl⟩
          exact hts hc
        · intro x hx
          rcases ua_L_cases x with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
          · exact absurd ⟨c, hx⟩ hneg
          · exact absurd hx hzero
          · obtain ⟨c', hc', hc'c⟩ := hcoin c hx
            exact ⟨ua_pos c', ⟨c', hc', rfl⟩, ua_pos_le_pos_iff.2 hc'c⟩
/-- `η_C`：最终为零的序列，字典序。 -/
def ua_eta (C : Type*) [LinearOrder C] := {x : Lex (ℕ → ua_L C) // ∃ n, ∀ k ≥ n, x k = ua_zero}
noncomputable instance {C : Type*} [LinearOrder C] : LinearOrder (ua_eta C) :=
  inferInstanceAs (LinearOrder {x : Lex (ℕ → ua_L C) // ∃ n, ∀ k ≥ n, x k = ua_zero})
/-- 支撑长度：其后全为零的最小界。 -/
noncomputable def ua_supp {C : Type*} [LinearOrder C] (x : ua_eta C) : ℕ := by
  classical
  exact Nat.find x.2
theorem ua_supp_spec {C : Type*} [LinearOrder C] (x : ua_eta C) :
    ∀ k ≥ ua_supp x, x.1 k = ua_zero := by
  classical
  unfold ua_supp
  exact Nat.find_spec x.2
/-- 字典序刻画：首个不同坐标决定大小。 -/
theorem ua_eta_lt_iff {C : Type*} [LinearOrder C] {x y : ua_eta C} :
    x < y ↔ ∃ i, (∀ j < i, x.1 j = y.1 j) ∧ x.1 i < y.1 i := Iff.rfl
theorem ua_eta_lt_of {C : Type*} [LinearOrder C] {x y : ua_eta C} {i : ℕ}
    (h₁ : ∀ j < i, x.1 j = y.1 j) (h₂ : x.1 i < y.1 i) : x < y := ⟨i, h₁, h₂⟩
/-- 移位：丢弃首坐标。 -/
def ua_shift {C : Type*} [LinearOrder C] (x : ua_eta C) : ua_eta C :=
  ⟨toLex (fun k => x.1 (k + 1)), by
    obtain ⟨n, hn⟩ := x.2
    exact ⟨n, fun k hk => hn (k + 1) (by omega)⟩⟩
/-- 长度 `n` 的词类型：`L` 的 `n` 重字典序积。 -/
@[reducible]
def ua_word.{u} (C : Type u) [LinearOrder C] : ℕ → Type u
  | 0 => ULift.{u} Unit
  | n + 1 => ua_L C ×ₗ ua_word C n
instance ua_word_linearOrder {C : Type*} [LinearOrder C] :
    ∀ n, LinearOrder (ua_word C n)
  | 0 => inferInstanceAs (LinearOrder (ULift Unit))
  | n + 1 => @Prod.Lex.instLinearOrder _ _ _ (ua_word_linearOrder n)
theorem ua_short_word {C : Type*} [LinearOrder C] (hC : ua_short C) :
    ∀ n, ua_short (ua_word C n)
  | 0 => ua_short_countable
  | n + 1 => ua_short_prod (ua_short_L hC) (ua_short_word hC n)
/-- 前缀词。 -/
def ua_pref {C : Type*} [LinearOrder C] : (n : ℕ) → ua_eta C → ua_word C n
  | 0, _ => ⟨()⟩
  | n + 1, x => (x.1 0, ua_pref n (ua_shift x))
theorem ua_pref_eq_imp {C : Type*} [LinearOrder C] :
    ∀ {n : ℕ} {x y : ua_eta C}, ua_pref n x = ua_pref n y → ∀ k < n, x.1 k = y.1 k := by
  intro n
  induction n with
  | zero => intro x y _ k hk; omega
  | succ n ih =>
    intro x y h k hk
    have h₁ : x.1 0 = y.1 0 := congrArg Prod.fst h
    have h₂ : ua_pref n (ua_shift x) = ua_pref n (ua_shift y) := congrArg Prod.snd h
    cases k with
    | zero => exact h₁
    | succ k => exact ih h₂ k (by omega)
theorem ua_pref_lt_imp {C : Type*} [LinearOrder C] :
    ∀ {n : ℕ} {x y : ua_eta C}, ua_pref n x < ua_pref n y → x < y := by
  intro n
  induction n with
  | zero => intro x y h; exact absurd h (lt_irrefl _)
  | succ n ih =>
    intro x y h
    have h' : toLex (x.1 0, ua_pref n (ua_shift x)) < toLex (y.1 0, ua_pref n (ua_shift y)) := h
    rcases Prod.Lex.lt_iff.1 h' with h₁ | ⟨h₁, h₂⟩
    · exact ua_eta_lt_of (fun j hj => by omega) h₁
    · have hshift : ua_shift x < ua_shift y := ih h₂
      obtain ⟨i, hi₁, hi₂⟩ := ua_eta_lt_iff.1 hshift
      refine ua_eta_lt_of (i := i + 1) ?_ hi₂
      intro j hj
      cases j with
      | zero => exact h₁
      | succ j => exact hi₁ j (by omega)
/-- `η_C` 短：支撑 ≤ n 的部分由长度 n 前缀的共尾集控制。 -/
theorem ua_short_eta {C : Type*} [LinearOrder C] (hC : ua_short C) :
    ua_short (ua_eta C) := by
  classical
  intro s hs
  obtain ⟨x₀, hx₀⟩ := hs
  -- 每个 n：支撑 ≤ n 的元的前缀集取可数共尾/共初始集，再选回代表元
  have key : ∀ n, ∃ D : Set (ua_word C n), D.Countable ∧
      (∀ p ∈ ua_pref n '' {x ∈ s | ua_supp x ≤ n}, ∃ q ∈ D, p ≤ q) ∧
      (∀ p ∈ ua_pref n '' {x ∈ s | ua_supp x ≤ n}, ∃ q ∈ D, q ≤ p) ∧
      D ⊆ ua_pref n '' {x ∈ s | ua_supp x ≤ n} := by
    intro n
    by_cases hP : (ua_pref n '' {x ∈ s | ua_supp x ≤ n}).Nonempty
    · obtain ⟨⟨D₁, hD₁, hD₁c, hD₁cof⟩, ⟨D₂, hD₂, hD₂c, hD₂coin⟩⟩ := ua_short_word hC n _ hP
      refine ⟨D₁ ∪ D₂, hD₁c.union hD₂c, ?_, ?_, union_subset hD₁ hD₂⟩
      · intro p hp
        obtain ⟨q, hq, hpq⟩ := hD₁cof p hp
        exact ⟨q, Or.inl hq, hpq⟩
      · intro p hp
        obtain ⟨q, hq, hqp⟩ := hD₂coin p hp
        exact ⟨q, Or.inr hq, hqp⟩
    · refine ⟨∅, countable_empty, ?_, ?_, empty_subset _⟩
      · intro p hp
        exact absurd ⟨p, hp⟩ hP
      · intro p hp
        exact absurd ⟨p, hp⟩ hP
  choose! D hDc hDcof hDcoin hDsub using key
  -- 代表元选择：前缀为 q、支撑 ≤ n 的 s 中元（不存在时取 x₀）
  let F : ∀ n, ua_word C n → ua_eta C := fun n q =>
    if h : ∃ x ∈ s, ua_supp x ≤ n ∧ ua_pref n x = q then Classical.choose h else x₀
  have hF : ∀ n q, q ∈ D n → F n q ∈ s ∧ ua_supp (F n q) ≤ n ∧ ua_pref n (F n q) = q := by
    intro n q hq
    obtain ⟨x, ⟨hxs, hsupp⟩, hpref⟩ := hDsub n hq
    have h : ∃ x ∈ s, ua_supp x ≤ n ∧ ua_pref n x = q := ⟨x, hxs, hsupp, hpref⟩
    simp only [F, dif_pos h]
    exact Classical.choose_spec h
  constructor
  · refine ⟨⋃ n, F n '' D n, ?_, countable_iUnion fun n => (hDc n).image _, ?_⟩
    · rintro x h
      obtain ⟨n, ⟨q, hq, rfl⟩⟩ := mem_iUnion.1 h
      exact (hF n q hq).1
    · intro x hx
      set n := ua_supp x with hn
      obtain ⟨q, hq, hpq⟩ := hDcof n (ua_pref n x) ⟨x, ⟨hx, le_rfl⟩, rfl⟩
      refine ⟨F n q, mem_iUnion.2 ⟨n, q, hq, rfl⟩, ?_⟩
      obtain ⟨-, hsupp, hpref⟩ := hF n q hq
      rcases hpq.lt_or_eq with hlt | heq
      · exact (ua_pref_lt_imp (by rw [hpref]; exact hlt)).le
      · -- 前缀相等且支撑均 ≤ n，故相等
        have : x = F n q := by
          apply Subtype.ext
          apply funext
          intro k
          by_cases hk : k < n
          · exact ua_pref_eq_imp (by rw [hpref]; exact heq) k hk
          · rw [ua_supp_spec x k (by omega), ua_supp_spec (F n q) k (by omega)]
        exact le_of_eq this
  · refine ⟨⋃ n, F n '' D n, ?_, countable_iUnion fun n => (hDc n).image _, ?_⟩
    · rintro x h
      obtain ⟨n, ⟨q, hq, rfl⟩⟩ := mem_iUnion.1 h
      exact (hF n q hq).1
    · intro x hx
      set n := ua_supp x with hn
      obtain ⟨q, hq, hqp⟩ := hDcoin n (ua_pref n x) ⟨x, ⟨hx, le_rfl⟩, rfl⟩
      refine ⟨F n q, mem_iUnion.2 ⟨n, q, hq, rfl⟩, ?_⟩
      obtain ⟨-, hsupp, hpref⟩ := hF n q hq
      rcases hqp.lt_or_eq with hlt | heq
      · exact (ua_pref_lt_imp (by rw [hpref]; exact hlt)).le
      · have : F n q = x := by
          apply Subtype.ext
          apply funext
          intro k
          by_cases hk : k < n
          · exact ua_pref_eq_imp (by rw [hpref]; exact heq) k hk
          · rw [ua_supp_spec (F n q) k (by omega), ua_supp_spec x k (by omega)]
        exact le_of_eq this
/-- 开强满射在取逆序下保持。 -/
theorem ua_open_dual {α : Type*} [LinearOrder α] (h : ua_open α) : ua_open αᵒᵈ := by
  intro s hs
  obtain ⟨F, hFmono, hFmem, hFsurj, hFfib⟩ := h (OrderDual.ofDual '' s) (hs.image _)
  refine ⟨fun x => OrderDual.toDual (F (OrderDual.ofDual x)), ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact hFmono hxy
  · intro x
    obtain ⟨z, hz, hzz⟩ := hFmem (OrderDual.ofDual x)
    show OrderDual.toDual (F (OrderDual.ofDual x)) ∈ s
    rw [← hzz]
    exact hz
  · intro z hz
    obtain ⟨x, hx⟩ := hFsurj (OrderDual.ofDual z) ⟨z, hz, rfl⟩
    exact ⟨OrderDual.toDual x, by simp [hx]⟩
  · intro x
    obtain ⟨⟨y, hyF, hyx⟩, ⟨y', hy'F, hxy'⟩⟩ := hFfib (OrderDual.ofDual x)
    constructor
    · exact ⟨OrderDual.toDual y', by show OrderDual.toDual (F y') = OrderDual.toDual (F (OrderDual.ofDual x)); rw [hy'F], hxy'⟩
    · exact ⟨OrderDual.toDual y, by show OrderDual.toDual (F y) = OrderDual.toDual (F (OrderDual.ofDual x)); rw [hyF], hyx⟩
/-- 开强满射的序映射到有限序：纤维无端点。 -/
theorem ua_open_finite {D ι : Type*} [LinearOrder D] [Nonempty D] [NoMaxOrder D]
    (hD : ua_open D) [LinearOrder ι] [Nonempty ι] [Finite ι] :
    ∃ F : D → ι, Monotone F ∧ Function.Surjective F ∧
      ∀ d, (∃ d' < d, F d' = F d) ∧ (∃ d'' > d, F d'' = F d) := by
  classical
  letI := Fintype.ofFinite ι
  -- 严格递增序列与秩函数给出 ι 的嵌入
  have key : ∀ p : D, ∃ q, p < q := fun p => exists_gt p
  choose nxt hnxt using key
  let a : ℕ → D := fun k => Nat.rec (motive := fun _ => D)
    (Classical.arbitrary D) (fun _ ih => nxt ih) k
  have ha_strict : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact hnxt (a k)
  let rank : ι → ℕ := fun k => (Finset.univ.filter (· < k)).card
  have hrank : StrictMono rank := by
    intro k k' hkk'
    apply Finset.card_lt_card
    constructor
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans hkk'
    · intro hsub
      have hk : k ∈ Finset.univ.filter (· < k') := by
        simp [hkk']
      have := hsub hk
      simp at this
  let emb : ι → D := a ∘ rank
  have hemb : StrictMono emb := ha_strict.comp hrank
  obtain ⟨G, hGmono, hGmem, hGsurj, hGfib⟩ :=
    hD (Set.range emb) ⟨emb (Classical.arbitrary ι), ⟨_, rfl⟩⟩
  have hex : ∀ d, ∃ k : ι, emb k = G d := fun d => hGmem d
  choose F hF using hex
  have hF_inj : ∀ {d k}, emb k = G d → F d = k := by
    intro d k hk
    apply hemb.injective
    rw [hF d, hk]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro d d' hdd'
    by_contra hcon
    push_neg at hcon
    have h1 : emb (F d') < emb (F d) := hemb hcon
    rw [hF d', hF d] at h1
    exact absurd (hGmono hdd') (not_le_of_gt h1)
  · intro k
    obtain ⟨d, hd⟩ := hGsurj (emb k) ⟨k, rfl⟩
    exact ⟨d, hF_inj hd.symm⟩
  · intro d
    obtain ⟨⟨d', hd'F, hd'd⟩, ⟨d'', hd''F, hdd''⟩⟩ := hGfib d
    constructor
    · refine ⟨d', hd'd, ?_⟩
      apply hemb.injective
      rw [hF d', hF d, hd'F]
    · refine ⟨d'', hdd'', ?_⟩
      apply hemb.injective
      rw [hF d'', hF d, hd''F]
/-- 分配引理 A：短序指标与目标之间的按序分配。 -/
theorem ua_alloc {α β : Type*} [LinearOrder α] [LinearOrder β]
    (hα : ua_short α) (hβ : ua_short β)
    {I : Set α} {T : Set β} (hI : I.Nonempty) (hT : T.Nonempty) :
    ∃ A : α → Set β, (∀ i ∈ I, (A i).Nonempty ∧ A i ⊆ T) ∧
      (∀ i ∈ I, ∀ i' ∈ I, i < i' → ∀ a ∈ A i, ∀ b ∈ A i', a ≤ b) ∧ (∀ z ∈ T, ∃ i ∈ I, z ∈ A i) := by
  obtain ⟨i, hi_mono, hi_mem, hi_coin, hi_cof⟩ := ua_exists_seq hα hI
  obtain ⟨c, hc_mono, hc_mem, hc_coin, hc_cof⟩ := ua_exists_seq hβ hT
  obtain ⟨A, h₁, h₂, h₃, -, -⟩ := ua_alloc_of_seq hi_mono hi_mem hi_coin hi_cof
    hc_mono hc_mem hc_coin hc_cof
  exact ⟨A, h₁, h₂, h₃⟩
/-- 分配引理 A（严格版）：指标集无端点时指标序列可取严格单调，
并暴露分配的区间/缝合形式。 -/
theorem ua_alloc_strict {α β : Type*} [LinearOrder α] [LinearOrder β]
    (hα : ua_short α) (hβ : ua_short β)
    {I : Set α} {T : Set β} (hI : I.Nonempty) (hT : T.Nonempty)
    (hImin : ∀ x ∈ I, ∃ y ∈ I, y < x) (hImax : ∀ x ∈ I, ∃ y ∈ I, x < y) :
    ∃ (i : ℤ → α) (c : ℤ → β) (A : α → Set β), StrictMono i ∧ (∀ j, i j ∈ I) ∧
      (∀ x ∈ I, ∃ j, i j ≤ x) ∧ (∀ x ∈ I, ∃ j, x ≤ i j) ∧ Monotone c ∧ (∀ j, c j ∈ T) ∧
      (∀ x ∈ T, ∃ j, c j ≤ x) ∧ (∀ x ∈ T, ∃ j, x ≤ c j) ∧ (∀ i ∈ I, (A i).Nonempty ∧ A i ⊆ T) ∧
      (∀ i ∈ I, ∀ i' ∈ I, i < i' → ∀ a ∈ A i, ∀ b ∈ A i', a ≤ b) ∧ (∀ z ∈ T, ∃ i ∈ I, z ∈ A i) ∧
      (∀ x ∈ I, ∀ j, i j = x → A x = ⋃ j ∈ {j | i j = x}, (Set.Icc (c (j - 1)) (c j) ∩ T)) ∧
      (∀ x ∈ I, (∀ j, i j ≠ x) → ∃ j, i j < x ∧ x < i (j + 1) ∧ A x = {c j}) := by
  obtain ⟨i, hi_strict, hi_mem, hi_coin, hi_cof⟩ := ua_exists_strict_seq hα hI hImin hImax
  obtain ⟨c, hc_mono, hc_mem, hc_coin, hc_cof⟩ := ua_exists_seq hβ hT
  obtain ⟨A, h₁, h₂, h₃, h₄, h₅⟩ := ua_alloc_of_seq hi_strict.monotone hi_mem
    hi_coin hi_cof hc_mono hc_mem hc_coin hc_cof
  exact ⟨i, c, A, hi_strict, hi_mem, hi_coin, hi_cof, hc_mono, hc_mem,
    hc_coin, hc_cof, h₁, h₂, h₃, h₄, h₅⟩
/-- 正分量内的区间：`L` 单调满射到 `[u,v]∩R`（负半与零取左端点）。 -/
theorem ua_interval_pos {C : Type*} [LinearOrder C] (hC : ua_open C)
    {R : Set (ua_L C)} (hR : ∀ z ∈ R, ∃ c, z = ua_pos c)
    {u v : ua_L C} (hu : u ∈ R) (hv : v ∈ R) (huv : u ≤ v) :
    ∃ φ : ua_L C → ua_L C, Monotone φ ∧ (∀ z, φ z ∈ Set.Icc u v ∩ R) ∧
      ∀ z ∈ Set.Icc u v ∩ R, ∃ w, φ w = z := by
  obtain ⟨u', rfl⟩ := hR u hu
  obtain ⟨v', rfl⟩ := hR v hv
  have huv' : u' ≤ v' := ua_pos_le_pos_iff.1 huv
  obtain ⟨G, hGmono, hGmem, hGsurj, -⟩ := hC
    {c | ua_pos c ∈ Set.Icc (ua_pos u') (ua_pos v') ∩ R}
    ⟨v', ⟨⟨ua_pos_le_pos_iff.2 huv', le_rfl⟩, hv⟩⟩
  let φ : ua_L C → ua_L C := fun l => match l with
    | Sum.inlₗ _ => ua_pos u'
    | Sum.inrₗ (Sum.inlₗ _) => ua_pos u'
    | Sum.inrₗ (Sum.inrₗ c) => ua_pos (G c)
  have hφ_neg : ∀ c, φ (ua_neg c) = ua_pos u' := fun c => rfl
  have hφ_zero : φ ua_zero = ua_pos u' := rfl
  have hφ_pos : ∀ c, φ (ua_pos c) = ua_pos (G c) := fun c => rfl
  have hGu : ∀ c, u' ≤ G c := by
    intro c
    have h := (hGmem c).1.1
    exact ua_pos_le_pos_iff.1 h
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro l l' hll'
    rcases ua_L_cases l with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩ <;>
      rcases ua_L_cases l' with ⟨c', rfl⟩ | rfl | ⟨c', rfl⟩
    · rw [hφ_neg, hφ_neg]
    · rw [hφ_neg, hφ_zero]
    · rw [hφ_neg, hφ_pos]
      exact ua_pos_le_pos_iff.2 (hGu c')
    · exact absurd hll' (not_le_of_gt (ua_neg_lt_zero c'))
    · rw [hφ_zero]
    · rw [hφ_zero, hφ_pos]
      exact ua_pos_le_pos_iff.2 (hGu c')
    · exact absurd hll' (not_le_of_gt (ua_neg_lt_pos c' c))
    · exact absurd hll' (not_le_of_gt (ua_zero_lt_pos c))
    · rw [hφ_pos, hφ_pos]
      exact ua_pos_le_pos_iff.2 (hGmono (ua_pos_le_pos_iff.1 hll'))
  · intro l
    rcases ua_L_cases l with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
    · rw [hφ_neg]
      exact ⟨⟨le_rfl, huv⟩, hu⟩
    · rw [hφ_zero]
      exact ⟨⟨le_rfl, huv⟩, hu⟩
    · rw [hφ_pos]
      exact hGmem c
  · intro z hz
    obtain ⟨c, rfl⟩ := hR z hz.2
    obtain ⟨c₀, hc₀⟩ := hGsurj c hz
    exact ⟨ua_pos c₀, by rw [hφ_pos, hc₀]⟩
/-- 负分量内的区间：`L` 单调满射到 `[u,v]∩R`（零与正半取右端点）。 -/
theorem ua_interval_neg {C : Type*} [LinearOrder C] (hC : ua_open C)
    {R : Set (ua_L C)} (hR : ∀ z ∈ R, ∃ c, z = ua_neg c)
    {u v : ua_L C} (hu : u ∈ R) (hv : v ∈ R) (huv : u ≤ v) :
    ∃ φ : ua_L C → ua_L C, Monotone φ ∧ (∀ z, φ z ∈ Set.Icc u v ∩ R) ∧
      ∀ z ∈ Set.Icc u v ∩ R, ∃ w, φ w = z := by
  obtain ⟨u', rfl⟩ := hR u hu
  obtain ⟨v', rfl⟩ := hR v hv
  have huv' : v' ≤ u' := ua_neg_le_neg_iff.1 huv
  obtain ⟨G, hGmono, hGmem, hGsurj, -⟩ := ua_open_dual hC
    {d : Cᵒᵈ | ua_neg (OrderDual.ofDual d) ∈
      Set.Icc (ua_neg u') (ua_neg v') ∩ R}
    ⟨OrderDual.toDual u', ⟨⟨le_rfl, huv⟩, hu⟩⟩
  let φ : ua_L C → ua_L C := fun l => match l with
    | Sum.inlₗ d => ua_neg (OrderDual.ofDual (G d))
    | Sum.inrₗ _ => ua_neg v'
  have hφ_neg : ∀ c, φ (ua_neg c) =
      ua_neg (OrderDual.ofDual (G (OrderDual.toDual c))) := fun c => rfl
  have hφ_zero : φ ua_zero = ua_neg v' := rfl
  have hφ_pos : ∀ c, φ (ua_pos c) = ua_neg v' := fun c => rfl
  have hGv : ∀ d, ua_neg (OrderDual.ofDual (G d)) ≤ ua_neg v' := fun d => (hGmem d).1.2
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro l l' hll'
    rcases ua_L_cases l with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩ <;>
      rcases ua_L_cases l' with ⟨c', rfl⟩ | rfl | ⟨c', rfl⟩
    · rw [hφ_neg, hφ_neg]
      have hcc' : c' ≤ c := ua_neg_le_neg_iff.1 hll'
      have hG : G (OrderDual.toDual c) ≤ G (OrderDual.toDual c') := hGmono hcc'
      exact ua_neg_le_neg_iff.2 hG
    · rw [hφ_neg, hφ_zero]
      exact hGv _
    · rw [hφ_neg, hφ_pos]
      exact hGv _
    · exact absurd hll' (not_le_of_gt (ua_neg_lt_zero c'))
    · rw [hφ_zero]
    · rw [hφ_zero, hφ_pos]
    · exact absurd hll' (not_le_of_gt (ua_neg_lt_pos c' c))
    · exact absurd hll' (not_le_of_gt (ua_zero_lt_pos c))
    · rw [hφ_pos, hφ_pos]
  · intro l
    rcases ua_L_cases l with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
    · rw [hφ_neg]
      exact hGmem _
    · rw [hφ_zero]
      exact ⟨⟨huv, le_rfl⟩, hv⟩
    · rw [hφ_pos]
      exact ⟨⟨huv, le_rfl⟩, hv⟩
  · intro z hz
    obtain ⟨c, rfl⟩ := hR z hz.2
    obtain ⟨d, hd⟩ := hGsurj (OrderDual.toDual c) hz
    refine ⟨ua_neg (OrderDual.ofDual d), ?_⟩
    show ua_neg (OrderDual.ofDual (G d)) = ua_neg c
    simp [hd]
/-- 零分量内的区间：常值映射。 -/
theorem ua_interval_zero {C : Type*} [LinearOrder C]
    {R : Set (ua_L C)} (hR : ∀ z ∈ R, z = ua_zero)
    {u v : ua_L C} (hu : u ∈ R) (hv : v ∈ R) (huv : u ≤ v) :
    ∃ φ : ua_L C → ua_L C, Monotone φ ∧ (∀ z, φ z ∈ Set.Icc u v ∩ R) ∧
      ∀ z ∈ Set.Icc u v ∩ R, ∃ w, φ w = z := by
  have hu0 : u = ua_zero := hR u hu
  have hv0 : v = ua_zero := hR v hv
  subst hu0
  subst hv0
  refine ⟨fun _ => ua_zero, monotone_const, ?_, ?_⟩
  · intro z
    show ua_zero ∈ Set.Icc ua_zero ua_zero ∩ R
    exact ⟨⟨le_rfl, le_rfl⟩, hu⟩
  · intro z hz
    exact ⟨ua_zero, (hR z hz.2).symm⟩
/-- 块构造（原文分配引理 B 的纤维步）：无端点纤维 `I` 上，
`I × L` 单调满射到分量 `R`。 -/
theorem ua_block {C D : Type*} [LinearOrder C] [LinearOrder D]
    (hC : ua_short C) (hD : ua_short D)
    {I : Set D} (hI : I.Nonempty)
    (hImin : ∀ x ∈ I, ∃ y ∈ I, y < x) (hImax : ∀ x ∈ I, ∃ y ∈ I, x < y)
    {R : Set (ua_L C)} (hR : R.Nonempty)
    (hinterval : ∀ u ∈ R, ∀ v ∈ R, u ≤ v →
      ∃ φ : ua_L C → ua_L C, Monotone φ ∧ (∀ z, φ z ∈ Set.Icc u v ∩ R) ∧
        ∀ z ∈ Set.Icc u v ∩ R, ∃ w, φ w = z) :
    ∃ e : D ×ₗ ua_L C → ua_L C, (∀ p, (ofLex p).1 ∈ I → e p ∈ R) ∧
      (∀ p p', (ofLex p).1 ∈ I → (ofLex p').1 ∈ I → p ≤ p' → e p ≤ e p') ∧
      (∀ z ∈ R, ∃ p, (ofLex p).1 ∈ I ∧ e p = z) := by
  classical
  obtain ⟨i, c, A, hi_strict, hi_mem, -, -, hc_mono, hc_mem, -, -,
    hA_ne, hA_ord, hA_cov, hA_active, hA_gap⟩ :=
    ua_alloc_strict hD (ua_short_L hC) hI hR hImin hImax
  have key : ∀ j : ℤ, ∃ φ : ua_L C → ua_L C, Monotone φ ∧
      (∀ z, φ z ∈ Set.Icc (c (j - 1)) (c j) ∩ R) ∧
      ∀ z ∈ Set.Icc (c (j - 1)) (c j) ∩ R, ∃ w, φ w = z :=
    fun j => hinterval (c (j - 1)) (hc_mem _) (c j) (hc_mem _)
      (hc_mono (by omega))
  choose! φ hφmono hφmem hφsurj using key
  obtain ⟨r₀, hr₀⟩ := hR
  let e : D ×ₗ ua_L C → ua_L C := fun p =>
    if h : ∃ j, i j = (ofLex p).1 then φ (Classical.choose h) (ofLex p).2
    else if hd : (ofLex p).1 ∈ I then Classical.choose (hA_ne _ hd).1
    else r₀
  have he_mem_A : ∀ p, (ofLex p).1 ∈ I → e p ∈ A (ofLex p).1 := by
    intro p hp
    by_cases h : ∃ j, i j = (ofLex p).1
    · have he : e p = φ (Classical.choose h) (ofLex p).2 := dif_pos h
      rw [he, hA_active _ hp _ (Classical.choose_spec h)]
      exact mem_biUnion (Classical.choose_spec h) (hφmem _ _)
    · have he : e p = Classical.choose (hA_ne _ hp).1 := by
        simp only [e, dif_neg h, dif_pos hp]
      rw [he]
      exact Classical.choose_spec (hA_ne _ hp).1
  refine ⟨e, fun p hp => (hA_ne _ hp).2 (he_mem_A p hp), ?_, ?_⟩
  · intro p p' hp hp' hpp'
    have hfst : (ofLex p).1 ≤ (ofLex p').1 := Prod.Lex.monotone_fst p p' hpp'
    by_cases hlt : (ofLex p).1 < (ofLex p').1
    · exact hA_ord _ hp _ hp' hlt _ (he_mem_A p hp) _ (he_mem_A p' hp')
    · have heq : (ofLex p).1 = (ofLex p').1 := le_antisymm hfst (le_of_not_gt hlt)
      have hsnd : (ofLex p).2 ≤ (ofLex p').2 := by
        rcases Prod.Lex.le_iff.1 hpp' with h | ⟨-, h⟩
        · exact absurd h (not_lt_of_ge heq.ge)
        · exact h
      by_cases h : ∃ j, i j = (ofLex p).1
      · have h' : ∃ j, i j = (ofLex p').1 := by
          obtain ⟨j, hj⟩ := h
          exact ⟨j, by rw [hj, heq]⟩
        have he : e p = φ (Classical.choose h) (ofLex p).2 := dif_pos h
        have he' : e p' = φ (Classical.choose h') (ofLex p').2 := dif_pos h'
        have hchoose : Classical.choose h = Classical.choose h' := by
          apply hi_strict.injective
          rw [Classical.choose_spec h, Classical.choose_spec h', heq]
        rw [he, he', hchoose]
        exact hφmono _ hsnd
      · have h' : ¬ ∃ j, i j = (ofLex p').1 := by
          rintro ⟨j, hj⟩
          exact h ⟨j, by rw [hj, heq]⟩
        obtain ⟨j, hj₁, hj₂, hAj⟩ := hA_gap _ hp (fun j hj => h ⟨j, hj⟩)
        obtain ⟨j', hj'₁, hj'₂, hAj'⟩ := hA_gap _ hp' (fun j hj => h' ⟨j, hj⟩)
        have hjj : j = j' := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : i (j + 1) ≤ i j' := hi_strict.monotone (by omega)
            rw [heq] at hj₂
            exact absurd (lt_of_le_of_lt h1 hj'₁) (not_lt_of_gt hj₂)
          · have h1 : i (j' + 1) ≤ i j := hi_strict.monotone (by omega)
            rw [← heq] at hj'₂
            exact absurd (lt_of_le_of_lt h1 hj₁) (not_lt_of_gt hj'₂)
        subst hjj
        have hep : e p = c j := by
          have hmem := he_mem_A p hp
          rw [hAj] at hmem
          exact hmem
        have hep' : e p' = c j := by
          have hmem := he_mem_A p' hp'
          rw [hAj'] at hmem
          exact hmem
        rw [hep, hep']
  · intro z hz
    obtain ⟨d, hdI, hzA⟩ := hA_cov z hz
    by_cases h : ∃ j, i j = d
    · obtain ⟨j, hj⟩ := h
      have h : ∃ j, i j = d := ⟨j, hj⟩
      rw [hA_active d hdI j hj] at hzA
      obtain ⟨j', hj'd, hz'⟩ := mem_iUnion₂.1 hzA
      have hjj : j' = j := hi_strict.injective (by rw [hj'd, hj])
      rw [hjj] at hz'
      obtain ⟨w, hw⟩ := hφsurj j z hz'
      refine ⟨toLex (d, w), hdI, ?_⟩
      have he : e (toLex (d, w)) = φ (Classical.choose h) w := dif_pos h
      rw [he]
      have hchoose : Classical.choose h = j :=
        hi_strict.injective (by rw [Classical.choose_spec h, hj])
      rw [hchoose, hw]
    · push_neg at h
      refine ⟨toLex (d, ua_zero), hdI, ?_⟩
      have hne : ¬ ∃ j, i j = d := fun ⟨j, hj⟩ => h j hj
      have he : e (toLex (d, ua_zero)) = Classical.choose (hA_ne d hdI).1 := by
        show (if h : ∃ j, i j = d then φ (Classical.choose h) ua_zero
          else if hd : d ∈ I then Classical.choose (hA_ne d hd).1 else r₀) = _
        rw [dif_neg hne, dif_pos hdI]
      rw [he]
      obtain ⟨j, -, -, hAj⟩ := hA_gap d hdI h
      have hz' : z = c j := by
        rw [hAj] at hzA
        exact hzA
      have hchoose : Classical.choose (hA_ne d hdI).1 ∈ A d := Classical.choose_spec (hA_ne d hdI).1
      have hchoose' : Classical.choose (hA_ne d hdI).1 = c j := by
        have hmem : Classical.choose (hA_ne d hdI).1 ∈ ({c j} : Set (ua_L C)) := by
          rw [← hAj]
          exact hchoose
        exact hmem
      rw [hchoose', hz']
/-- 分量组装：有限个有序分量各自有区间映射时，`D × L` 单调满射
到分量之并（原文分配引理 B 中 `D×L` 的分量步）。 -/
theorem ua_comp {C D ι : Type*} [LinearOrder C] [LinearOrder D] [LinearOrder ι]
    [Nonempty D] [NoMaxOrder D] [Nonempty ι] [Finite ι]
    (hCshort : ua_short C) (hDshort : ua_short D) (hDopen : ua_open D)
    (comp : ι → Set (ua_L C)) (hne : ∀ k, (comp k).Nonempty)
    (hord : ∀ k k', k < k' → ∀ a ∈ comp k, ∀ b ∈ comp k', a < b)
    (hinterval : ∀ k, ∀ u ∈ comp k, ∀ v ∈ comp k, u ≤ v →
      ∃ φ : ua_L C → ua_L C, Monotone φ ∧ (∀ z, φ z ∈ Set.Icc u v ∩ comp k) ∧
        ∀ z ∈ Set.Icc u v ∩ comp k, ∃ w, φ w = z) :
    ∃ e : D ×ₗ ua_L C → ua_L C, Monotone e ∧
      (∀ p, e p ∈ ⋃ k, comp k) ∧ (∀ z ∈ ⋃ k, comp k, ∃ p, e p = z) := by
  obtain ⟨F, hFmono, hFsurj, hFfib⟩ := ua_open_finite (ι := ι) hDopen
  -- 每条纤维上用块构造
  have key : ∀ k : ι, ∃ e : D ×ₗ ua_L C → ua_L C, (∀ p, (ofLex p).1 ∈ F ⁻¹' {k} → e p ∈ comp k) ∧
      (∀ p p', (ofLex p).1 ∈ F ⁻¹' {k} → (ofLex p').1 ∈ F ⁻¹' {k} → p ≤ p' → e p ≤ e p') ∧
      (∀ z ∈ comp k, ∃ p, (ofLex p).1 ∈ F ⁻¹' {k} ∧ e p = z) := by
    intro k
    obtain ⟨d₀, hd₀⟩ := hFsurj k
    refine ua_block hCshort hDshort ⟨d₀, hd₀⟩ ?_ ?_ (hne k) (hinterval k)
    · intro d hd
      obtain ⟨⟨d', hd'd, hd'F⟩, -⟩ := hFfib d
      exact ⟨d', by show F d' = k; rw [hd'F]; exact hd, hd'd⟩
    · intro d hd
      obtain ⟨-, ⟨d'', hd''d, hd''F⟩⟩ := hFfib d
      exact ⟨d'', by show F d'' = k; rw [hd''F]; exact hd, hd''d⟩
  choose! e he_mem he_mono he_surj using key
  refine ⟨fun p => e (F (ofLex p).1) p, ?_, ?_, ?_⟩
  · intro p p' hpp'
    show e (F (ofLex p).1) p ≤ e (F (ofLex p').1) p'
    have hfst : (ofLex p).1 ≤ (ofLex p').1 := Prod.Lex.monotone_fst p p' hpp'
    have hk : F (ofLex p).1 ≤ F (ofLex p').1 := hFmono hfst
    rcases hk.lt_or_eq with hlt | heq
    · exact (hord _ _ hlt _ (he_mem _ p rfl) _ (he_mem _ p' rfl)).le
    · have : F (ofLex p).1 = F (ofLex p').1 := heq
      rw [this]
      exact he_mono _ p p' this rfl hpp'
  · intro p
    exact mem_iUnion.2 ⟨F (ofLex p).1, he_mem _ p rfl⟩
  · intro z hz
    obtain ⟨k, hzk⟩ := mem_iUnion.1 hz
    obtain ⟨p, hpI, hpz⟩ := he_surj k z hzk
    refine ⟨p, ?_⟩
    have : F (ofLex p).1 = k := hpI
    show e (F (ofLex p).1) p = z
    rw [this, hpz]
/-- `D × L` 单调满射到 `L` 的任意非空子集 `R`
（原文分配引理 B 的断言：`D` 为 `C` 或 `C*`）。 -/
theorem ua_prod_L_surj {C D : Type*} [LinearOrder C] [LinearOrder D]
    [Nonempty D] [NoMaxOrder D]
    (hCshort : ua_short C) (hCopen : ua_open C)
    (hDshort : ua_short D) (hDopen : ua_open D)
    {R : Set (ua_L C)} (hR : R.Nonempty) :
    ∃ e : D ×ₗ ua_L C → ua_L C, Monotone e ∧ (∀ p, e p ∈ R) ∧ (∀ z ∈ R, ∃ p, e p = z) := by
  classical
  -- R 的负、零、正三部分
  let part : Fin 3 → Set (ua_L C) := ![{z ∈ R | ∃ c, z = ua_neg c},
    {z ∈ R | z = ua_zero}, {z ∈ R | ∃ c, z = ua_pos c}]
  have hpart_sub : ∀ k, part k ⊆ R := by
    intro k
    fin_cases k <;> intro z hz <;> exact hz.1
  have hpart_union : ⋃ k : {k // (part k).Nonempty}, part k.1 = R := by
    apply Subset.antisymm
    · exact iUnion_subset fun k => hpart_sub k.1
    · intro z hz
      rcases ua_L_cases z with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
      · exact mem_iUnion.2 ⟨⟨0, ⟨ua_neg c, hz, c, rfl⟩⟩, hz, c, rfl⟩
      · exact mem_iUnion.2 ⟨⟨1, ⟨ua_zero, hz, rfl⟩⟩, hz, rfl⟩
      · exact mem_iUnion.2 ⟨⟨2, ⟨ua_pos c, hz, c, rfl⟩⟩, hz, c, rfl⟩
  have hne_ι : Nonempty {k // (part k).Nonempty} := by
    obtain ⟨z, hz⟩ := hR
    rcases ua_L_cases z with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
    · exact ⟨⟨0, ⟨ua_neg c, hz, c, rfl⟩⟩⟩
    · exact ⟨⟨1, ⟨ua_zero, hz, rfl⟩⟩⟩
    · exact ⟨⟨2, ⟨ua_pos c, hz, c, rfl⟩⟩⟩
  obtain ⟨e, hemono, hemem, hesurj⟩ := ua_comp hCshort hDshort hDopen
    (fun k : {k // (part k).Nonempty} => part k.1)
    (fun k => k.2)
    (by
      intro k k' hkk' a ha b hb
      obtain ⟨k, hk⟩ := k
      obtain ⟨k', hk'⟩ := k'
      fin_cases k <;> fin_cases k' <;>
        simp only [part, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at ha hb
      · exact absurd hkk' (lt_irrefl _)
      · obtain ⟨c, rfl⟩ := ha.2
        rw [hb.2]
        exact ua_neg_lt_zero c
      · obtain ⟨c, rfl⟩ := ha.2
        obtain ⟨c', rfl⟩ := hb.2
        exact ua_neg_lt_pos c c'
      · simp at hkk'
      · exact absurd hkk' (lt_irrefl _)
      · rw [ha.2]
        obtain ⟨c', rfl⟩ := hb.2
        exact ua_zero_lt_pos c'
      · simp at hkk'
      · simp at hkk'
      · exact absurd hkk' (lt_irrefl _))
    (by
      intro k
      obtain ⟨k, hk⟩ := k
      fin_cases k
      · show ∀ u ∈ part 0, ∀ v ∈ part 0, u ≤ v → _
        intro u hu v hv huv
        exact ua_interval_neg hCopen (fun z hz => (show z ∈ {z ∈ R | ∃ c, z = ua_neg c} from hz).2) hu hv huv
      · show ∀ u ∈ part 1, ∀ v ∈ part 1, u ≤ v → _
        intro u hu v hv huv
        exact ua_interval_zero (fun z hz => (show z ∈ {z ∈ R | z = ua_zero} from hz).2) hu hv huv
      · show ∀ u ∈ part 2, ∀ v ∈ part 2, u ≤ v → _
        intro u hu v hv huv
        exact ua_interval_pos hCopen (fun z hz => (show z ∈ {z ∈ R | ∃ c, z = ua_pos c} from hz).2) hu hv huv)
  refine ⟨e, hemono, fun p => hpart_union ▸ hemem p, fun z hz => ?_⟩
  exact hesurj z (hpart_union.symm ▸ hz)
/-- 分配引理 B（两字母锚定字母表）：`L²` 单调满射到 `S`，
且 `(0,z)` 恒映到锚点 `b`，`b` 的纤维在 `(0,0)` 两侧均有点。 -/
theorem ua_alloc_B {C : Type*} [LinearOrder C] [Nonempty C]
    [NoMinOrder C] [NoMaxOrder C]
    (hCshort : ua_short C) (hCopen : ua_open C)
    {S : Set (ua_L C)} (hS : S.Nonempty) {b : ua_L C} (hb : b ∈ S) :
    ∃ e : ua_L C ×ₗ ua_L C → ua_L C, Monotone e ∧ (∀ q, e q ∈ S) ∧ (∀ z ∈ S, ∃ q, e q = z) ∧
      (∀ z, e (toLex (ua_zero, z)) = b) ∧ (∃ q < toLex (ua_zero, ua_zero), e q = b) ∧
      (∃ q > toLex (ua_zero, ua_zero), e q = b) := by
  -- 左半 C*×L 映到 S∩(-∞,b]，右半 C×L 映到 S∩[b,∞)
  obtain ⟨eL, heLmono, heLmem, heLsurj⟩ := ua_prod_L_surj hCshort hCopen
    (ua_short_dual hCshort) (ua_open_dual hCopen)
    (R := {z ∈ S | z ≤ b}) ⟨b, hb, le_rfl⟩
  obtain ⟨eR, heRmono, heRmem, heRsurj⟩ := ua_prod_L_surj hCshort hCopen
    hCshort hCopen (R := {z ∈ S | b ≤ z}) ⟨b, hb, le_rfl⟩
  let e : ua_L C ×ₗ ua_L C → ua_L C := fun q => match (ofLex q).1 with
    | Sum.inlₗ d => eL (toLex (d, (ofLex q).2))
    | Sum.inrₗ (Sum.inlₗ _) => b
    | Sum.inrₗ (Sum.inrₗ c) => eR (toLex (c, (ofLex q).2))
  have he_neg : ∀ c z, e (ua_neg c, z) = eL (toLex (OrderDual.toDual c, z)) := fun c z => rfl
  have he_zero : ∀ z, e (ua_zero, z) = b := fun z => rfl
  have he_pos : ∀ c z, e (ua_pos c, z) = eR (toLex (c, z)) := fun c z => rfl
  have he_mem : ∀ q, e q ∈ S := by
    intro q
    obtain ⟨x, z⟩ := q
    rcases ua_L_cases x with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩
    · have : e (ua_neg c, z) ∈ S := (heLmem _).1
      rwa [he_neg] at this ⊢
    · have : e (ua_zero, z) = b := he_zero z
      rwa [this]
    · have : e (ua_pos c, z) ∈ S := (heRmem _).1
      rwa [he_pos] at this ⊢
  refine ⟨e, ?_, he_mem, ?_, he_zero, ?_, ?_⟩
  · intro q q' hqq'
    obtain ⟨x, z⟩ := q
    obtain ⟨x', z'⟩ := q'
    have hfst : x ≤ x' := Prod.Lex.monotone_fst _ _ hqq'
    have hsnd : x = x' → z ≤ z' := by
      intro hxx
      rcases Prod.Lex.le_iff.1 hqq' with h | ⟨-, h⟩
      · exact absurd h (not_lt_of_ge hxx.ge)
      · exact h
    rcases ua_L_cases x with ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩ <;>
      rcases ua_L_cases x' with ⟨c', rfl⟩ | rfl | ⟨c', rfl⟩
    · rw [he_neg, he_neg]
      apply heLmono
      rw [Prod.Lex.le_iff']
      constructor
      · show c' ≤ c
        exact ua_neg_le_neg_iff.1 hfst
      · intro hcc
        apply hsnd
        have : c = c' := by
          have h := congrArg OrderDual.ofDual hcc
          exact h
        rw [this]
    · rw [he_neg, he_zero]
      exact (heLmem _).2
    · rw [he_neg, he_pos]
      exact (heLmem _).2.trans (heRmem _).2
    · exact absurd hfst (not_le_of_gt (ua_neg_lt_zero c'))
    · rw [he_zero, he_zero]
    · rw [he_zero, he_pos]
      exact (heRmem _).2
    · exact absurd hfst (not_le_of_gt (ua_neg_lt_pos c' c))
    · exact absurd hfst (not_le_of_gt (ua_zero_lt_pos c))
    · rw [he_pos, he_pos]
      apply heRmono
      rw [Prod.Lex.le_iff']
      constructor
      · exact ua_pos_le_pos_iff.1 hfst
      · intro hcc
        exact hsnd (by have hcc' : c = c' := hcc; rw [hcc'])
  · intro z hz
    rcases le_total z b with hzb | hbz
    · obtain ⟨p, hp⟩ := heLsurj z ⟨hz, hzb⟩
      obtain ⟨d, w⟩ := p
      exact ⟨toLex (ua_neg (OrderDual.ofDual d), w), by
        show e (ua_neg (OrderDual.ofDual d), w) = z
        rw [he_neg]
        exact hp⟩
    · obtain ⟨p, hp⟩ := heRsurj z ⟨hz, hbz⟩
      obtain ⟨c, w⟩ := p
      exact ⟨toLex (ua_pos c, w), by show e (ua_pos c, w) = z; rw [he_pos]; exact hp⟩
  · obtain ⟨p, hp⟩ := heLsurj b ⟨hb, le_rfl⟩
    obtain ⟨d, w⟩ := p
    refine ⟨toLex (ua_neg (OrderDual.ofDual d), w), ?_, by
      show e (ua_neg (OrderDual.ofDual d), w) = b
      rw [he_neg]
      exact hp⟩
    rw [Prod.Lex.lt_iff]
    exact Or.inl (ua_neg_lt_zero _)
  · obtain ⟨p, hp⟩ := heRsurj b ⟨hb, le_rfl⟩
    obtain ⟨c, w⟩ := p
    refine ⟨toLex (ua_pos c, w), ?_, by show e (ua_pos c, w) = b; rw [he_pos]; exact hp⟩
    show toLex (ua_zero, ua_zero) < toLex (ua_pos c, w)
    rw [Prod.Lex.lt_iff]
    exact Or.inl (ua_zero_lt_pos c)
section
variable {C : Type*} [LinearOrder C] [Nonempty C] [NoMinOrder C] [NoMaxOrder C]
  (hCshort : ua_short C) (hCopen : ua_open C)
/-- 递归步（原文 §3 一步细化）：活动柱的目标集 `T`（成员共享长度
`n` 前缀）按下一对源字母分配； distinguished 块 `(0,0)` 恒赋
最小支撑元 `a`。 -/
theorem ua_step (hCshort : ua_short C) (hCopen : ua_open C) {T : Set (ua_eta C)} {t : ℕ → ua_L C} {n : ℕ}
    (hT : T.Nonempty) (hpre : ∀ z ∈ T, ∀ k < n, z.1 k = t k) :
    ∃ a, a ∈ T ∧ (∀ z ∈ T, ua_supp a ≤ ua_supp z) ∧ ∃ Aq : ua_L C ×ₗ ua_L C → Set (ua_eta C),
      ∃ e : ua_L C ×ₗ ua_L C → ua_L C, (∀ q, (Aq q).Nonempty ∧ Aq q ⊆ T ∧ ∀ z ∈ Aq q, z.1 n = e q) ∧
        (∀ q q', q < q' → ∀ z ∈ Aq q, ∀ z' ∈ Aq q', z ≤ z') ∧ (∀ z ∈ T, ∃ q, z ∈ Aq q) ∧
        Aq (toLex (ua_zero, ua_zero)) = {a} := by
  classical
  -- 最小支撑元 a
  have hex : ∃ m, ∃ z ∈ T, ua_supp z = m := ⟨ua_supp hT.some, hT.some, hT.some_mem, rfl⟩
  obtain ⟨a, haT, ha_supp⟩ := Nat.find_spec hex
  have hmin : ∀ z ∈ T, ua_supp a ≤ ua_supp z := by
    intro z hz
    have h := Nat.find_min' hex ⟨z, hz, rfl⟩
    rw [ha_supp]
    exact h
  -- 第 n 坐标值集 S 与锚点 b = a n，分配引理 B 给 e
  let S : Set (ua_L C) := {s | ∃ z ∈ T, z.1 n = s}
  have hbS : a.1 n ∈ S := ⟨a, haT, rfl⟩
  obtain ⟨e, hemono, hemem, hesurj, heanchor, hleft, hright⟩ :=
    ua_alloc_B hCshort hCopen ⟨a.1 n, hbS⟩ hbS
  set q0 : ua_L C ×ₗ ua_L C := toLex (ua_zero, ua_zero) with hq0
  have heq0 : e q0 = a.1 n := heanchor ua_zero
  -- s ≠ b 的纤维上用分配引理 A
  have keyS : ∀ s, ∃ A : ua_L C ×ₗ ua_L C → Set (ua_eta C), s ∈ S → s ≠ a.1 n →
      (∀ q ∈ e ⁻¹' {s}, (A q).Nonempty ∧ A q ⊆ {z ∈ T | z.1 n = s}) ∧
      (∀ q ∈ e ⁻¹' {s}, ∀ q' ∈ e ⁻¹' {s}, q < q' → ∀ z ∈ A q, ∀ z' ∈ A q', z ≤ z') ∧
      (∀ z ∈ {z ∈ T | z.1 n = s}, ∃ q ∈ e ⁻¹' {s}, z ∈ A q) := by
    intro s
    by_cases hs : s ∈ S ∧ s ≠ a.1 n
    · obtain ⟨⟨z₀, hz₀T, hz₀⟩, hsne⟩ := hs
      obtain ⟨q₀, hq₀⟩ := hesurj s ⟨z₀, hz₀T, hz₀⟩
      obtain ⟨A, h₁, h₂, h₃⟩ := ua_alloc
        (ua_short_prod (ua_short_L hCshort) (ua_short_L hCshort))
        (ua_short_eta hCshort) (I := e ⁻¹' {s}) (T := {z ∈ T | z.1 n = s})
        ⟨q₀, hq₀⟩ ⟨z₀, hz₀T, hz₀⟩
      exact ⟨A, fun _ _ => ⟨h₁, h₂, h₃⟩⟩
    · exact ⟨fun _ => ∅, fun hsS hsne => absurd ⟨hsS, hsne⟩ hs⟩
  choose! As hAs using keyS
  -- distinguished 纤维的下/上半
  have keyL : ∃ A : ua_L C ×ₗ ua_L C → Set (ua_eta C), {z ∈ T | z.1 n = a.1 n ∧ z < a}.Nonempty →
      (∀ q ∈ {q | e q = a.1 n ∧ q < q0}, (A q).Nonempty ∧ A q ⊆ {z ∈ T | z.1 n = a.1 n ∧ z < a}) ∧
      (∀ q ∈ {q | e q = a.1 n ∧ q < q0}, ∀ q' ∈ {q | e q = a.1 n ∧ q < q0},
        q < q' → ∀ z ∈ A q, ∀ z' ∈ A q', z ≤ z') ∧ (∀ z ∈ {z ∈ T | z.1 n = a.1 n ∧ z < a},
        ∃ q ∈ {q | e q = a.1 n ∧ q < q0}, z ∈ A q) := by
    by_cases hne : {z ∈ T | z.1 n = a.1 n ∧ z < a}.Nonempty
    · obtain ⟨q₀, hq₀lt, hq₀e⟩ := hleft
      obtain ⟨A, h₁, h₂, h₃⟩ := ua_alloc
        (ua_short_prod (ua_short_L hCshort) (ua_short_L hCshort))
        (ua_short_eta hCshort) (I := {q | e q = a.1 n ∧ q < q0})
        (T := {z ∈ T | z.1 n = a.1 n ∧ z < a}) ⟨q₀, hq₀e, hq₀lt⟩ hne
      exact ⟨A, fun _ => ⟨h₁, h₂, h₃⟩⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hne⟩
  obtain ⟨AL, hAL⟩ := keyL
  have keyR : ∃ A : ua_L C ×ₗ ua_L C → Set (ua_eta C), {z ∈ T | z.1 n = a.1 n ∧ a < z}.Nonempty →
      (∀ q ∈ {q | e q = a.1 n ∧ q0 < q}, (A q).Nonempty ∧ A q ⊆ {z ∈ T | z.1 n = a.1 n ∧ a < z}) ∧
      (∀ q ∈ {q | e q = a.1 n ∧ q0 < q}, ∀ q' ∈ {q | e q = a.1 n ∧ q0 < q},
        q < q' → ∀ z ∈ A q, ∀ z' ∈ A q', z ≤ z') ∧ (∀ z ∈ {z ∈ T | z.1 n = a.1 n ∧ a < z},
        ∃ q ∈ {q | e q = a.1 n ∧ q0 < q}, z ∈ A q) := by
    by_cases hne : {z ∈ T | z.1 n = a.1 n ∧ a < z}.Nonempty
    · obtain ⟨q₀, hq₀gt, hq₀e⟩ := hright
      obtain ⟨A, h₁, h₂, h₃⟩ := ua_alloc
        (ua_short_prod (ua_short_L hCshort) (ua_short_L hCshort))
        (ua_short_eta hCshort) (I := {q | e q = a.1 n ∧ q0 < q})
        (T := {z ∈ T | z.1 n = a.1 n ∧ a < z}) ⟨q₀, hq₀e, hq₀gt⟩ hne
      exact ⟨A, fun _ => ⟨h₁, h₂, h₃⟩⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hne⟩
  obtain ⟨AR, hAR⟩ := keyR
  -- 组装 Aq
  let Aq : ua_L C ×ₗ ua_L C → Set (ua_eta C) := fun q =>
    if q = q0 then {a}
    else if e q = a.1 n then
      if q < q0 then
        if {z ∈ T | z.1 n = a.1 n ∧ z < a}.Nonempty then AL q else {a}
      else if {z ∈ T | z.1 n = a.1 n ∧ a < z}.Nonempty then AR q else {a}
    else As (e q) q
  have hAq0 : Aq q0 = {a} := if_pos rfl
  -- 每块的基本性质
  have hAq : ∀ q, (Aq q).Nonempty ∧ Aq q ⊆ T ∧ ∀ z ∈ Aq q, z.1 n = e q := by
    intro q
    by_cases hq : q = q0
    · subst hq
      rw [hAq0]
      exact ⟨⟨a, rfl⟩, singleton_subset_iff.2 haT,
        fun z hz => by have hza : z = a := hz; rw [hza, heq0]⟩
    · by_cases he : e q = a.1 n
      · by_cases hlt : q < q0
        · by_cases hne : {z ∈ T | z.1 n = a.1 n ∧ z < a}.Nonempty
          · have hAq_eq : Aq q = AL q := by
              simp only [Aq]
              rw [if_neg hq, if_pos he, if_pos hlt, if_pos hne]
            rw [hAq_eq]
            obtain ⟨hne', hsub, -⟩ := hAL hne
            obtain ⟨hne'', hsub'⟩ := hne' q ⟨he, hlt⟩
            exact ⟨hne'', fun z hz => (hsub' hz).1, fun z hz => by rw [(hsub' hz).2.1, he]⟩
          · have hAq_eq : Aq q = {a} := by
              simp only [Aq]
              rw [if_neg hq, if_pos he, if_pos hlt, if_neg hne]
            rw [hAq_eq]
            exact ⟨⟨a, rfl⟩, singleton_subset_iff.2 haT,
              fun z hz => by have hza : z = a := hz; rw [hza, he]⟩
        · have hgt : q0 < q := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hq)
          by_cases hne : {z ∈ T | z.1 n = a.1 n ∧ a < z}.Nonempty
          · have hAq_eq : Aq q = AR q := by
              simp only [Aq]
              rw [if_neg hq, if_pos he, if_neg hlt, if_pos hne]
            rw [hAq_eq]
            obtain ⟨hne', hsub, -⟩ := hAR hne
            obtain ⟨hne'', hsub'⟩ := hne' q ⟨he, hgt⟩
            exact ⟨hne'', fun z hz => (hsub' hz).1, fun z hz => by rw [(hsub' hz).2.1, he]⟩
          · have hAq_eq : Aq q = {a} := by
              simp only [Aq]
              rw [if_neg hq, if_pos he, if_neg hlt, if_neg hne]
            rw [hAq_eq]
            exact ⟨⟨a, rfl⟩, singleton_subset_iff.2 haT,
              fun z hz => by have hza : z = a := hz; rw [hza, he]⟩
      · have hAq_eq : Aq q = As (e q) q := by
          simp only [Aq]
          rw [if_neg hq, if_neg he]
        rw [hAq_eq]
        obtain ⟨hne', hsub, -⟩ := hAs (e q) (hemem q) he
        obtain ⟨hne'', hsub'⟩ := hne' q rfl
        exact ⟨hne'', fun z hz => (hsub' hz).1, fun z hz => (hsub' hz).2⟩
  -- distinguished 纤维内与 a 的比较
  have hAq_b : ∀ q, e q = a.1 n → ∀ z ∈ Aq q,
      (q < q0 → z ≤ a) ∧ (q = q0 → z = a) ∧ (q0 < q → a ≤ z) := by
    intro q he z hz
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      by_cases hq : q = q0
      · subst hq; exact absurd hlt (lt_irrefl _)
      · by_cases hne : {z ∈ T | z.1 n = a.1 n ∧ z < a}.Nonempty
        · have hAq_eq : Aq q = AL q := by
            simp only [Aq]
            rw [if_neg hq, if_pos he, if_pos hlt, if_pos hne]
          rw [hAq_eq] at hz
          exact ((hAL hne).1 q ⟨he, hlt⟩).2 hz |>.2.2.le
        · have hAq_eq : Aq q = {a} := by
            simp only [Aq]
            rw [if_neg hq, if_pos he, if_pos hlt, if_neg hne]
          rw [hAq_eq] at hz
          exact le_of_eq (show z = a from hz)
    · intro hq
      subst hq
      rw [hAq0] at hz
      exact hz
    · intro hgt
      by_cases hq : q = q0
      · subst hq; exact absurd hgt (lt_irrefl _)
      · have hlt : ¬ q < q0 := not_lt_of_gt hgt
        by_cases hne : {z ∈ T | z.1 n = a.1 n ∧ a < z}.Nonempty
        · have hAq_eq : Aq q = AR q := by
            simp only [Aq]
            rw [if_neg hq, if_pos he, if_neg hlt, if_pos hne]
          rw [hAq_eq] at hz
          exact ((hAR hne).1 q ⟨he, hgt⟩).2 hz |>.2.2.le
        · have hAq_eq : Aq q = {a} := by
            simp only [Aq]
            rw [if_neg hq, if_pos he, if_neg hlt, if_neg hne]
          rw [hAq_eq] at hz
          exact le_of_eq (show z = a from hz).symm
  refine ⟨a, haT, hmin, Aq, e, hAq, ?_, ?_, hAq0⟩
  · -- 单调性：先比 e 值，再比纤维内
    intro q q' hqq' z hz z' hz'
    have he_le : e q ≤ e q' := hemono hqq'.le
    rcases he_le.lt_or_eq with hlt | heq
    · have hzT : z ∈ T := (hAq q).2.1 hz
      have hz'T : z' ∈ T := (hAq q').2.1 hz'
      have hzn : z.1 n = e q := (hAq q).2.2 z hz
      have hz'n : z'.1 n = e q' := (hAq q').2.2 z' hz'
      exact (ua_eta_lt_of (fun k hk => by
        rw [hpre z hzT k hk, hpre z' hz'T k hk])
        (by rw [hzn, hz'n]; exact hlt)).le
    · by_cases hb : e q = a.1 n
      · have hb' : e q' = a.1 n := by rw [← heq, hb]
        rcases lt_trichotomy q q0 with h1 | h1 | h1 <;>
          rcases lt_trichotomy q' q0 with h2 | h2 | h2
        · -- 同在下半：AL 排序或同为 {a}
          by_cases hne : {z ∈ T | z.1 n = a.1 n ∧ z < a}.Nonempty
          · have hAq_eq : Aq q = AL q := by
              simp only [Aq]
              rw [if_neg (ne_of_lt h1), if_pos hb, if_pos h1, if_pos hne]
            have hAq_eq' : Aq q' = AL q' := by
              simp only [Aq]
              rw [if_neg (ne_of_lt h2), if_pos hb', if_pos h2, if_pos hne]
            rw [hAq_eq] at hz
            rw [hAq_eq'] at hz'
            exact (hAL hne).2.1 q ⟨hb, h1⟩ q' ⟨hb', h2⟩ hqq' z hz z' hz'
          · have hAq_eq : Aq q = {a} := by
              simp only [Aq]
              rw [if_neg (ne_of_lt h1), if_pos hb, if_pos h1, if_neg hne]
            have hAq_eq' : Aq q' = {a} := by
              simp only [Aq]
              rw [if_neg (ne_of_lt h2), if_pos hb', if_pos h2, if_neg hne]
            rw [hAq_eq] at hz
            rw [hAq_eq'] at hz'
            rw [show z = a from hz, show z' = a from hz']
        · subst h2
          rw [hAq0] at hz'
          exact ((hAq_b q hb z hz).1 h1).trans
            (le_of_eq (show z' = a from hz').symm)
        · exact ((hAq_b q hb z hz).1 h1).trans
            ((hAq_b q' hb' z' hz').2.2 h2)
        · subst h1
          exact absurd hqq' (not_lt_of_gt h2)
        · subst h1; subst h2
          rw [hAq0] at hz hz'
          rw [show z = a from hz, show z' = a from hz']
        · subst h1
          rw [hAq0] at hz
          exact (le_of_eq (show z = a from hz)).trans
            ((hAq_b q' hb' z' hz').2.2 h2)
        · exact absurd (h1.trans hqq') (not_lt_of_gt h2)
        · subst h2
          exact absurd hqq' (not_lt_of_gt h1)
        · by_cases hne : {z ∈ T | z.1 n = a.1 n ∧ a < z}.Nonempty
          · have hAq_eq : Aq q = AR q := by
              simp only [Aq]
              rw [if_neg (ne_of_gt h1), if_pos hb, if_neg (not_lt_of_gt h1), if_pos hne]
            have hAq_eq' : Aq q' = AR q' := by
              simp only [Aq]
              rw [if_neg (ne_of_gt h2), if_pos hb', if_neg (not_lt_of_gt h2), if_pos hne]
            rw [hAq_eq] at hz
            rw [hAq_eq'] at hz'
            exact (hAR hne).2.1 q ⟨hb, h1⟩ q' ⟨hb', h2⟩ hqq' z hz z' hz'
          · have hAq_eq : Aq q = {a} := by
              simp only [Aq]
              rw [if_neg (ne_of_gt h1), if_pos hb, if_neg (not_lt_of_gt h1), if_neg hne]
            have hAq_eq' : Aq q' = {a} := by
              simp only [Aq]
              rw [if_neg (ne_of_gt h2), if_pos hb', if_neg (not_lt_of_gt h2), if_neg hne]
            rw [hAq_eq] at hz
            rw [hAq_eq'] at hz'
            rw [show z = a from hz, show z' = a from hz']
      · -- 同一非 distinguished 纤维：As 排序
        have hsS : e q ∈ S := hemem q
        have hAq_eq : Aq q = As (e q) q := by
          simp only [Aq]
          rw [if_neg (fun hq => hb (by rw [hq, heq0])), if_neg hb]
        have hAq_eq' : Aq q' = As (e q) q' := by
          simp only [Aq]
          rw [if_neg (fun hq => hb (by rw [heq, hq, heq0])),
            if_neg (fun h => hb (by rw [heq, h])), ← heq]
        rw [hAq_eq] at hz
        rw [hAq_eq'] at hz'
        exact (hAs (e q) hsS hb).2.1 q rfl q' heq.symm hqq' z hz z' hz'
  · -- 覆盖
    intro z hzT
    by_cases hb : z.1 n = a.1 n
    · rcases lt_trichotomy z a with h | h | h
      · have hne : {z ∈ T | z.1 n = a.1 n ∧ z < a}.Nonempty := ⟨z, hzT, hb, h⟩
        obtain ⟨q, ⟨hqe, hqlt⟩, hzq⟩ := (hAL hne).2.2 z ⟨hzT, hb, h⟩
        refine ⟨q, ?_⟩
        have hAq_eq : Aq q = AL q := by
          simp only [Aq]
          rw [if_neg (ne_of_lt hqlt), if_pos hqe, if_pos hqlt, if_pos hne]
        rw [hAq_eq]
        exact hzq
      · exact ⟨q0, by rw [hAq0]; exact h⟩
      · have hne : {z ∈ T | z.1 n = a.1 n ∧ a < z}.Nonempty := ⟨z, hzT, hb, h⟩
        obtain ⟨q, ⟨hqe, hqgt⟩, hzq⟩ := (hAR hne).2.2 z ⟨hzT, hb, h⟩
        refine ⟨q, ?_⟩
        have hAq_eq : Aq q = AR q := by
          simp only [Aq]
          rw [if_neg (ne_of_gt hqgt), if_pos hqe, if_neg (not_lt_of_gt hqgt), if_pos hne]
        rw [hAq_eq]
        exact hzq
    · obtain ⟨q, hqe, hzq⟩ := (hAs (z.1 n) ⟨z, hzT, rfl⟩ hb).2.2 z ⟨hzT, rfl⟩
      refine ⟨q, ?_⟩
      have hAq_eq : Aq q = As (e q) q := by
        simp only [Aq]
        rw [if_neg (fun hq => hb (by rw [← hqe, hq, heq0])),
          if_neg (fun h => hb (by rw [← hqe, h]))]
      have hqe' : e q = z.1 n := hqe
      rw [hAq_eq, hqe']
      exact hzq
end
/-- 源字母对（原文把源序列两两分组）。 -/
def ua_srcblock {C : Type*} [LinearOrder C] (x : ua_eta C) (n : ℕ) :
    ua_L C ×ₗ ua_L C := toLex (x.1 (2 * n), x.1 (2 * n + 1))
/-- distinguished 源块 `(0,0)`。 -/
def ua_q0 {C : Type*} [LinearOrder C] : ua_L C ×ₗ ua_L C := toLex (ua_zero, ua_zero)
/-- 沿源 `x` 的活动柱状态递归：目标集与已定前缀。 -/
def ua_state {C : Type*} [LinearOrder C]
    (AqF : Set (ua_eta C) → (ℕ → ua_L C) → ℕ → ua_L C ×ₗ ua_L C → Set (ua_eta C))
    (eF : Set (ua_eta C) → (ℕ → ua_L C) → ℕ → ua_L C ×ₗ ua_L C → ua_L C)
    (A : Set (ua_eta C)) (x : ua_eta C) :
    ℕ → Set (ua_eta C) × (ℕ → ua_L C)
  | 0 => (A, fun _ => ua_zero)
  | n + 1 =>
    let s := ua_state AqF eF A x n
    (AqF s.1 s.2 n (ua_srcblock x n), Function.update s.2 n (eF s.1 s.2 n (ua_srcblock x n)))
/-- 沿目标 `z` 的链状态递归：目标集、已定前缀与所选源块。 -/
def ua_chain {C : Type*} [LinearOrder C]
    (AqF : Set (ua_eta C) → (ℕ → ua_L C) → ℕ → ua_L C ×ₗ ua_L C → Set (ua_eta C))
    (eF : Set (ua_eta C) → (ℕ → ua_L C) → ℕ → ua_L C ×ₗ ua_L C → ua_L C)
    (qc : Set (ua_eta C) → (ℕ → ua_L C) → ℕ → ua_L C ×ₗ ua_L C)
    (A : Set (ua_eta C)) :
    ℕ → Set (ua_eta C) × (ℕ → ua_L C) × (ua_L C ×ₗ ua_L C)
  | 0 => (A, fun _ => ua_zero, qc A (fun _ => ua_zero) 0)
  | n + 1 =>
    let s := ua_chain AqF eF qc A n
    let T' := AqF s.1 s.2.1 n s.2.2
    let t' := Function.update s.2.1 n (eF s.1 s.2.1 n s.2.2)
    (T', t', qc T' t' (n + 1))
section
variable {C : Type*} [LinearOrder C] [Nonempty C] [NoMinOrder C] [NoMaxOrder C]
/-- 主定理（原文 Theorem）：`C` 短、开强满射、无端点，则 `η_C`
开强满射。锚定有限词递归：源两两分组，首次出现 `(0,0)` 块时
输出活动柱的最小支撑元。 -/
theorem ua_main (hCshort : ua_short C) (hCopen : ua_open C) :
    ua_open (ua_eta C) := by
  intro A hA
  classical
  -- 递归步全域化（不变量不成立时取垃圾值）
  have hstep : ∀ (T : Set (ua_eta C)) (t : ℕ → ua_L C) (n : ℕ),
      ∃ (a : ua_eta C) (Aq : ua_L C ×ₗ ua_L C → Set (ua_eta C))
        (e : ua_L C ×ₗ ua_L C → ua_L C), T.Nonempty → (∀ z ∈ T, ∀ k < n, z.1 k = t k) →
        a ∈ T ∧ (∀ z ∈ T, ua_supp a ≤ ua_supp z) ∧
        (∀ q, (Aq q).Nonempty ∧ Aq q ⊆ T ∧ ∀ z ∈ Aq q, z.1 n = e q) ∧
        (∀ q q', q < q' → ∀ z ∈ Aq q, ∀ z' ∈ Aq q', z ≤ z') ∧
        (∀ z ∈ T, ∃ q, z ∈ Aq q) ∧ Aq ua_q0 = {a} := by
    intro T t n
    by_cases h : T.Nonempty ∧ ∀ z ∈ T, ∀ k < n, z.1 k = t k
    · obtain ⟨a, haT, hmin, Aq, e, h₁, h₂, h₃, h₄⟩ := ua_step hCshort hCopen h.1 h.2
      exact ⟨a, Aq, e, fun _ _ => ⟨haT, hmin, h₁, h₂, h₃, h₄⟩⟩
    · exact ⟨⟨toLex (fun _ => ua_zero), ⟨0, fun k _ => rfl⟩⟩, fun _ => ∅,
        fun _ => ua_zero, fun hT hpre => absurd ⟨hT, hpre⟩ h⟩
  choose aF AqF eF hstepF using hstep
  have hN : ∀ x : ua_eta C, ∃ n, ua_srcblock x n = ua_q0 := by
    intro x
    refine ⟨ua_supp x, ?_⟩
    show toLex (x.1 (2 * ua_supp x), x.1 (2 * ua_supp x + 1)) = toLex (ua_zero, ua_zero)
    rw [ua_supp_spec x _ (by omega), ua_supp_spec x _ (by omega)]
  let N : ua_eta C → ℕ := fun x => Nat.find (hN x)
  let F : ua_eta C → ua_eta C := fun x =>
    aF (ua_state AqF eF A x (N x)).1 (ua_state AqF eF A x (N x)).2 (N x)
  have hinv : ∀ x n, (ua_state AqF eF A x n).1.Nonempty ∧ (ua_state AqF eF A x n).1 ⊆ A ∧
      ∀ z ∈ (ua_state AqF eF A x n).1, ∀ k < n, z.1 k = (ua_state AqF eF A x n).2 k := by
    intro x n
    induction n with
    | zero =>
      exact ⟨hA, Subset.rfl, fun z _ k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ n ih =>
      obtain ⟨hne, hsub, hpre⟩ := ih
      obtain ⟨-, -, hAq, -, -, -⟩ := hstepF _ _ _ hne hpre
      refine ⟨(hAq _).1, fun z hz => hsub ((hAq _).2.1 hz), ?_⟩
      intro z hz k hk
      by_cases hkn : k = n
      · subst hkn
        show z.1 k = Function.update (ua_state AqF eF A x k).2 k _ k
        rw [Function.update_self]
        exact (hAq _).2.2 z hz
      · have hk' : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
        show z.1 k = Function.update (ua_state AqF eF A x n).2 n _ k
        rw [Function.update_of_ne hkn]
        exact hpre z ((hAq _).2.1 hz) k hk'
  have hstep_at := fun x n => hstepF _ _ _ (hinv x n).1 (hinv x n).2.2
  have hsub_state : ∀ x {n m}, n ≤ m → (ua_state AqF eF A x m).1 ⊆ (ua_state AqF eF A x n).1 := by
    intro x n m hnm
    induction m with
    | zero =>
      have : n = 0 := Nat.eq_zero_of_le_zero hnm
      subst this
      exact Subset.rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hnm with rfl | h
      · exact Subset.rfl
      · exact fun z hz => ih (Nat.le_of_lt_succ h)
          ((hstep_at x m).2.2.1 _ |>.2.1 hz)
  have hF_mem : ∀ x n, n ≤ N x → F x ∈ AqF (ua_state AqF eF A x n).1 (ua_state AqF eF A x n).2 n
        (ua_srcblock x n) := by
    intro x n hn
    rcases eq_or_lt_of_le hn with rfl | h
    · have hb : ua_srcblock x (N x) = ua_q0 := Nat.find_spec (hN x)
      rw [hb, (hstep_at x (N x)).2.2.2.2.2]
      exact rfl
    · exact hsub_state x h (hstep_at x (N x)).1
  have hstate_eq : ∀ {x y : ua_eta C} (n : ℕ), (∀ k < n, ua_srcblock x k = ua_srcblock y k) →
      ua_state AqF eF A x n = ua_state AqF eF A y n := by
    intro x y n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      have hih := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      show (AqF _ _ n (ua_srcblock x n), Function.update _ n _) =
        (AqF _ _ n (ua_srcblock y n), Function.update _ n _)
      rw [hih, h n (Nat.lt_succ_self n)]
  -- 单调性
  have hFmono : Monotone F := by
    intro x y hxy
    by_cases hdiff : ∃ n, n ≤ min (N x) (N y) ∧ ua_srcblock x n ≠ ua_srcblock y n
    · obtain ⟨hn_le, hn_ne⟩ := Nat.find_spec hdiff
      set n := Nat.find hdiff with hn_def
      have hblocks_lt : ∀ k < n, ua_srcblock x k = ua_srcblock y k := by
        intro k hk
        by_contra hne'
        exact Nat.find_min hdiff hk ⟨le_trans hk.le hn_le, hne'⟩
      have hstate : ua_state AqF eF A x n = ua_state AqF eF A y n := hstate_eq n hblocks_lt
      have hlt : ua_srcblock x n < ua_srcblock y n := by
        have hxy' : x < y := lt_of_le_of_ne hxy
          (fun h => hn_ne (by rw [h]))
        obtain ⟨i, hagree, hi⟩ := ua_eta_lt_iff.1 hxy'
        have hcoord : ∀ k < n, x.1 (2 * k) = y.1 (2 * k) ∧ x.1 (2 * k + 1) = y.1 (2 * k + 1) := by
          intro k hk
          have h := hblocks_lt k hk
          exact ⟨congrArg (fun q => (ofLex q).1) h, congrArg (fun q => (ofLex q).2) h⟩
        by_cases hi1 : i < 2 * n
        · exfalso
          have hk : i / 2 < n := by omega
          have hmod : i % 2 = 0 ∨ i % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · have hi_eq : i = 2 * (i / 2) := by omega
            have := (hcoord (i / 2) hk).1
            rw [← hi_eq] at this
            exact absurd hi (not_lt_of_ge this.ge)
          · have hi_eq : i = 2 * (i / 2) + 1 := by omega
            have := (hcoord (i / 2) hk).2
            rw [← hi_eq] at this
            exact absurd hi (not_lt_of_ge this.ge)
        · by_cases hi2 : i = 2 * n
          · subst hi2
            exact Prod.Lex.lt_iff.2 (Or.inl hi)
          · by_cases hi3 : i = 2 * n + 1
            · subst hi3
              exact Prod.Lex.lt_iff.2
                (Or.inr ⟨hagree _ (by omega), hi⟩)
            · exfalso
              have hgt : 2 * n + 1 < i := by omega
              exact hn_ne (by
                show toLex (x.1 (2 * n), x.1 (2 * n + 1)) = toLex (y.1 (2 * n), y.1 (2 * n + 1))
                rw [hagree _ (by omega), hagree _ hgt])
      have hFx := hF_mem x n (le_trans hn_le (min_le_left _ _))
      have hFy := hF_mem y n (le_trans hn_le (min_le_right _ _))
      rw [hstate] at hFx
      exact (hstep_at y n).2.2.2.1 _ _ hlt _ hFx _ hFy
    · have hblocks : ∀ k ≤ min (N x) (N y), ua_srcblock x k = ua_srcblock y k := by
        intro k hk
        by_contra hne'
        exact hdiff ⟨k, hk, hne'⟩
      have hN_eq : N x = N y := by
        rcases le_total (N x) (N y) with h | h
        · have hb : ua_srcblock y (N x) = ua_q0 :=
            (hblocks (N x) (by rw [min_eq_left h])).symm.trans
              (Nat.find_spec (hN x))
          have hle : N y ≤ N x := Nat.find_min' (hN y) hb
          omega
        · have hb : ua_srcblock x (N y) = ua_q0 := (hblocks (N y) (by rw [min_eq_right h])).trans
              (Nat.find_spec (hN y))
          have hle : N x ≤ N y := Nat.find_min' (hN x) hb
          omega
      have hstate : ua_state AqF eF A x (N x) = ua_state AqF eF A y (N x) :=
        hstate_eq (N x) (fun k hk => hblocks k (by
          have : min (N x) (N y) = N x := by rw [hN_eq, min_self]
          omega))
      have hF_eq : F x = F y := by
        show aF _ _ (N x) = aF _ _ (N y)
        rw [hstate, hN_eq]
      exact le_of_eq hF_eq
  refine ⟨F, hFmono, fun x => (hinv x (N x)).2.1 (hstep_at x (N x)).1, ?_, ?_⟩
  · -- 满射：沿 z 的链构造原像
    intro z hzA
    have hqc_choice : ∀ (T : Set (ua_eta C)) (t : ℕ → ua_L C) (n : ℕ),
        ∃ q, T.Nonempty → (∀ w ∈ T, ∀ k < n, w.1 k = t k) → z ∈ T →
          z ∈ AqF T t n q ∧ (q = ua_q0 → z = aF T t n) := by
      intro T t n
      by_cases h : T.Nonempty ∧ (∀ w ∈ T, ∀ k < n, w.1 k = t k) ∧ z ∈ T
      · obtain ⟨hne, hpre, hzT⟩ := h
        obtain ⟨q, hq⟩ := (hstepF T t n hne hpre).2.2.2.2.1 z hzT
        refine ⟨q, fun _ _ _ => ⟨hq, ?_⟩⟩
        intro hq0
        rw [hq0, (hstepF T t n hne hpre).2.2.2.2.2] at hq
        exact hq
      · exact ⟨ua_q0, fun hne hpre hzT => absurd ⟨hne, hpre, hzT⟩ h⟩
    choose qc hqc using hqc_choice
    have hchain : ∀ n, (ua_chain AqF eF qc A n).1.Nonempty ∧ (ua_chain AqF eF qc A n).1 ⊆ A ∧
        (∀ w ∈ (ua_chain AqF eF qc A n).1, ∀ k < n, w.1 k = (ua_chain AqF eF qc A n).2.1 k) ∧
        z ∈ (ua_chain AqF eF qc A n).1 ∧ (ua_chain AqF eF qc A n).2.2 =
          qc (ua_chain AqF eF qc A n).1 (ua_chain AqF eF qc A n).2.1 n := by
      intro n
      induction n with
      | zero =>
        exact ⟨hA, Subset.rfl, fun w _ k hk => absurd hk (Nat.not_lt_zero k), hzA, rfl⟩
      | succ n ih =>
        obtain ⟨hne, hsub, hpre, hzT, hqc_eq⟩ := ih
        obtain ⟨-, -, hAq, -, -, -⟩ := hstepF _ _ _ hne hpre
        obtain ⟨hzq, -⟩ := hqc _ _ _ hne hpre hzT
        rw [← hqc_eq] at hzq
        refine ⟨(hAq _).1, fun w hw => hsub ((hAq _).2.1 hw), ?_, hzq, rfl⟩
        intro w hw k hk
        by_cases hkn : k = n
        · subst hkn
          show w.1 k = Function.update (ua_chain AqF eF qc A k).2.1 k _ k
          rw [Function.update_self]
          exact (hAq _).2.2 w hw
        · have hk' : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
          show w.1 k = Function.update (ua_chain AqF eF qc A n).2.1 n _ k
          rw [Function.update_of_ne hkn]
          exact hpre w ((hAq _).2.1 hw) k hk'
    have hstep_chain := fun n => hstepF _ _ _ (hchain n).1 (hchain n).2.2.1
    -- 链在 supp z 处 distinguished 元即 z
    have ha_eq : aF (ua_chain AqF eF qc A (ua_supp z)).1
        (ua_chain AqF eF qc A (ua_supp z)).2.1 (ua_supp z) = z := by
      set a := aF (ua_chain AqF eF qc A (ua_supp z)).1
        (ua_chain AqF eF qc A (ua_supp z)).2.1 (ua_supp z) with ha_def
      have haT : a ∈ (ua_chain AqF eF qc A (ua_supp z)).1 := (hstep_chain _).1
      have hzT : z ∈ (ua_chain AqF eF qc A (ua_supp z)).1 := (hchain _).2.2.2.1
      have hpre := (hchain (ua_supp z)).2.2.1
      have hsupp : ua_supp a ≤ ua_supp z := (hstep_chain _).2.1 z hzT
      apply Subtype.ext
      show (a.1 : ℕ → ua_L C) = z.1
      funext k
      by_cases hk : k < ua_supp z
      · rw [hpre a haT k hk, hpre z hzT k hk]
      · rw [ua_supp_spec a k (le_trans hsupp (le_of_not_gt hk)), ua_supp_spec z k (le_of_not_gt hk)]
    -- 原像：前 supp z 块取链的 qc，其后为零
    let w : ℕ → ua_L C := fun k =>
      if k / 2 < ua_supp z then
        if k % 2 = 0 then (ofLex ((ua_chain AqF eF qc A (k / 2)).2.2)).1
        else (ofLex ((ua_chain AqF eF qc A (k / 2)).2.2)).2
      else ua_zero
    have hw : ∀ k ≥ 2 * ua_supp z, w k = ua_zero := by
      intro k hk
      show (if k / 2 < ua_supp z then _ else ua_zero) = ua_zero
      rw [if_neg (by omega)]
    let x : ua_eta C := ⟨toLex w, ⟨2 * ua_supp z, hw⟩⟩
    have hblock_x : ∀ n < ua_supp z, ua_srcblock x n = (ua_chain AqF eF qc A n).2.2 := by
      intro n hn
      have hw1 : w (2 * n) = (ofLex ((ua_chain AqF eF qc A n).2.2)).1 := by
        show (if 2 * n / 2 < ua_supp z then
          if 2 * n % 2 = 0 then _ else _ else ua_zero) = _
        rw [if_pos (by omega), if_pos (by omega), show 2 * n / 2 = n by omega]
      have hw2 : w (2 * n + 1) = (ofLex ((ua_chain AqF eF qc A n).2.2)).2 := by
        show (if (2 * n + 1) / 2 < ua_supp z then
          if (2 * n + 1) % 2 = 0 then _ else _ else ua_zero) = _
        rw [if_pos (by omega), if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
      show toLex (w (2 * n), w (2 * n + 1)) = _
      rw [hw1, hw2]
      exact (Prod.eta _).symm
    have hblock_N : ua_srcblock x (ua_supp z) = ua_q0 := by
      show toLex (w (2 * ua_supp z), w (2 * ua_supp z + 1)) = toLex (ua_zero, ua_zero)
      rw [hw _ (le_refl _), hw _ (by omega)]
    have hstate_chain : ∀ n ≤ ua_supp z, ua_state AqF eF A x n =
          ((ua_chain AqF eF qc A n).1, (ua_chain AqF eF qc A n).2.1) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        have hn' : n < ua_supp z := Nat.lt_of_succ_le hn
        have hih := ih hn'.le
        show (AqF _ _ n (ua_srcblock x n), Function.update _ n _) =
          (AqF _ _ n (ua_chain AqF eF qc A n).2.2, Function.update _ n _)
        rw [hih, hblock_x n hn']
    have hNx_le : N x ≤ ua_supp z := Nat.find_min' (hN x) hblock_N
    refine ⟨x, ?_⟩
    rcases eq_or_lt_of_le hNx_le with hNx | hNx
    · show aF _ _ (N x) = z
      rw [hstate_chain (N x) hNx_le, hNx]
      exact ha_eq
    · have hb : ua_srcblock x (N x) = ua_q0 := Nat.find_spec (hN x)
      rw [hblock_x (N x) hNx] at hb
      obtain ⟨-, hq0_imp⟩ := hqc _ _ _ (hchain (N x)).1
        (hchain (N x)).2.2.1 (hchain (N x)).2.2.2.1
      rw [(hchain (N x)).2.2.2.2] at hb
      show aF _ _ (N x) = z
      rw [hstate_chain (N x) hNx_le]
      exact (hq0_imp hb).symm
  · -- 纤维无端点：远处坐标改负/正字母
    intro x
    obtain ⟨c⟩ : Nonempty C := inferInstance
    -- 改一坐标不改变 F（块与状态在终止前不变）
    have hF_update : ∀ (v : ua_L C) (m : ℕ), 2 * (N x + 1) ≤ m → ∃ y : ua_eta C, F y = F x ∧
          (∀ j < m, y.1 j = x.1 j) ∧ y.1 m = v := by
      intro v m hm
      refine ⟨⟨toLex (fun k => if k = m then v else x.1 k), ⟨max (ua_supp x) (m + 1), fun k hk => by
          show (if k = m then v else x.1 k) = ua_zero
          rw [if_neg (by omega : k ≠ m)]
          exact ua_supp_spec x k (le_trans (le_max_left _ _) hk)⟩⟩, ?_, fun j hj => by
          show (if j = m then v else x.1 j) = x.1 j
          rw [if_neg (ne_of_lt hj)], by
          show (if m = m then v else x.1 m) = v
          rw [if_pos rfl]⟩
      set y : ua_eta C := ⟨toLex (fun k => if k = m then v else x.1 k), by
        exact ⟨max (ua_supp x) (m + 1), fun k hk => by
          show (if k = m then v else x.1 k) = ua_zero
          rw [if_neg (by omega : k ≠ m)]
          exact ua_supp_spec x k (le_trans (le_max_left _ _) hk)⟩⟩ with hy_def
      have hblock_y : ∀ n ≤ N x, ua_srcblock y n = ua_srcblock x n := by
        intro n hn
        show toLex ((if 2 * n = m then v else x.1 (2 * n)),
          (if 2 * n + 1 = m then v else x.1 (2 * n + 1))) = toLex (x.1 (2 * n), x.1 (2 * n + 1))
        rw [if_neg (by omega : 2 * n ≠ m), if_neg (by omega : 2 * n + 1 ≠ m)]
      have hNy : N y = N x := by
        have h1 : N y ≤ N x := Nat.find_min' (hN y) (by
          rw [hblock_y (N x) (le_refl _)]
          exact Nat.find_spec (hN x))
        have h2 : N x ≤ N y := Nat.find_min' (hN x) (by
          rw [← hblock_y (N y) h1]
          exact Nat.find_spec (hN y))
        exact le_antisymm h1 h2
      show aF _ _ (N y) = aF _ _ (N x)
      rw [hNy, hstate_eq (N x) (fun k hk => hblock_y k hk.le)]
    obtain ⟨y₁, hF₁, hagree₁, hval₁⟩ := hF_update (ua_neg c) (max (ua_supp x) (2 * (N x + 1)))
        (le_max_right _ _)
    obtain ⟨y₂, hF₂, hagree₂, hval₂⟩ := hF_update (ua_pos c) (max (ua_supp x) (2 * (N x + 1)))
        (le_max_right _ _)
    refine ⟨⟨y₁, hF₁, ?_⟩, ⟨y₂, hF₂, ?_⟩⟩
    · apply ua_eta_lt_of (i := max (ua_supp x) (2 * (N x + 1)))
      · exact hagree₁
      · rw [hval₁, ua_supp_spec x _ (le_max_left _ _)]
        exact ua_neg_lt_zero c
    · apply ua_eta_lt_of (i := max (ua_supp x) (2 * (N x + 1)))
      · intro j hj
        exact (hagree₂ j hj).symm
      · rw [hval₂, ua_supp_spec x _ (le_max_left _ _)]
        exact ua_zero_lt_pos c
end
