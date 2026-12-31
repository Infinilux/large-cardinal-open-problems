import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-!
# 无茎 Laver 树：向上闭包核心

形式化范围：原文 Theorem 2 的组合核心。设 `K` 为 `ω^{<ω}` 的前缀闭树，
`T` 为逐层坐标向上闭包
`T = {s : ∃ u ∈ K, |u| = |s| ∧ ∀ i, u i ≤ s i}`。证明：

* `T` 是树（前缀闭）；
* 恒等式 (1)：`[T] = {f : ∃ b ∈ [K], ∀ i, b i ≤ f i}`，
  反向包含按原文用 König 引理（有限分叉树 `K_f` 中逐级取
  仍有任意长扩张的后继）；
* 任一 `b ∈ [K]` 给出 Hechler 树 `H_b = {s : ∀ i < |s|, b i ≤ s i}`，
  且 `[H_b] ⊆ [T]`；
* 每棵无茎 Laver 树都有分支落在 `[H_b]` 中，故没有 Laver 树
  整体落在 `[T]` 的补集内。

`K` 与分支 `b` 以假设参数进入（实例存在，如全树与常零分支；
原文取 Kleene 树，其存在性不在此形式化）。未做部分：Kleene 树
存在性、超算术性、`T` 的递归性与泛函 `Ψ` 的可计算性、
Theorem 1 的二分法。
-/

namespace Sl

/-- `f` 的长 `n` 初始段。 -/
def sl_pre (f : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map f

/-- 前缀闭（树）。 -/
def sl_tree (K : Set (List ℕ)) : Prop :=
  ∀ ⦃s⦄, s ∈ K → ∀ ⦃t⦄, t <+: s → t ∈ K

/-- 树的体：`f` 的每个初始段都在 `K` 中。 -/
def sl_body (K : Set (List ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ n, sl_pre f n ∈ K

/-- 等长且逐坐标 `≤`。 -/
def sl_le (u s : List ℕ) : Prop :=
  u.length = s.length ∧
    ∀ i (hu : i < u.length) (hs : i < s.length), u[i]'hu ≤ s[i]'hs

/-- 逐层坐标向上闭包 `T`。 -/
def sl_up (K : Set (List ℕ)) : Set (List ℕ) :=
  {s | ∃ u ∈ K, sl_le u s}

/-- 无茎 Laver 树：每节点有无限多直接后继。 -/
def sl_laver (L : Set (List ℕ)) : Prop :=
  [] ∈ L ∧ sl_tree L ∧ ∀ s ∈ L, {m | s ++ [m] ∈ L}.Infinite

/-- 无茎 Hechler 树：每节点有余有限多直接后继。 -/
def sl_hechler (H : Set (List ℕ)) : Prop :=
  [] ∈ H ∧ sl_tree H ∧ ∀ s ∈ H, {m | s ++ [m] ∉ H}.Finite

/-- 主分支 `b` 的逐坐标上界树 `H_b`。 -/
def sl_major (b : ℕ → ℕ) : Set (List ℕ) :=
  {s | sl_le (sl_pre b s.length) s}

/-- 按后继选择函数 `g` 逐级延长的节点序列。 -/
def sl_seq (g : List ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => sl_seq g n ++ [g (sl_seq g n)]

theorem sl_pre_length (f : ℕ → ℕ) (n : ℕ) : (sl_pre f n).length = n := by
  simp [sl_pre]

theorem sl_pre_succ (f : ℕ → ℕ) (n : ℕ) :
    sl_pre f (n + 1) = sl_pre f n ++ [f n] := by
  simp [sl_pre, List.range_succ]

theorem sl_pre_getElem (f : ℕ → ℕ) {n i : ℕ} (h : i < (sl_pre f n).length) :
    (sl_pre f n)[i]'h = f i := by
  simp [sl_pre]

theorem sl_seq_length (g : List ℕ → ℕ) (n : ℕ) : (sl_seq g n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sl_seq, ih]

/-- 选择序列的节点正是所选分支的初始段。 -/
theorem sl_seq_eq_pre (g : List ℕ → ℕ) (n : ℕ) :
    sl_seq g n = sl_pre (fun i => g (sl_seq g i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sl_seq, ih, sl_pre_succ, ← ih]

/-- 逐坐标 `≤` 对前缀封闭：`s` 的前缀由见证的等长前缀见证。 -/
theorem sl_le_prefix {u s t : List ℕ} (h : sl_le u s) (ht : t <+: s) :
    sl_le (u.take t.length) t := by
  obtain ⟨w, rfl⟩ := ht
  have hlen : t.length ≤ u.length := by
    have := h.1; simp at this; omega
  refine ⟨by rw [List.length_take, Nat.min_eq_left hlen], fun i hu hs => ?_⟩
  have hi : i < u.length := by
    simp [List.length_take] at hu; omega
  have := h.2 i hi (by simp; omega)
  simpa [List.getElem_append, hs] using this

/-- 向上闭包 `T` 是树。 -/
theorem sl_up_tree {K : Set (List ℕ)} (hK : sl_tree K) : sl_tree (sl_up K) := by
  rintro s ⟨u, hu, hle⟩ t ht
  exact ⟨u.take t.length, hK hu ⟨u.drop t.length, List.take_append_drop _ _⟩,
    sl_le_prefix hle ht⟩

/-- 空串在 `T` 中当且仅当在 `K` 中。 -/
theorem sl_nil_mem_up {K : Set (List ℕ)} : [] ∈ sl_up K ↔ [] ∈ K := by
  constructor
  · rintro ⟨u, hu, hle⟩
    have : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hle.1)
    rwa [this] at hu
  · intro h
    exact ⟨[], h, rfl, fun i hi _ => absurd hi (by simp)⟩

/-- 恒等式 (1)：`[T] = {f : ∃ b ∈ [K], ∀ i, b i ≤ f i}`。 -/
theorem sl_body_up_iff {K : Set (List ℕ)} (hK : sl_tree K) (f : ℕ → ℕ) :
    sl_body (sl_up K) f ↔ ∃ b, sl_body K b ∧ ∀ i, b i ≤ f i := by
  constructor
  · intro hf
    -- `K_f`：`K` 中逐坐标不超过 `f` 的节点；`good`：有任意长扩张。
    set Kf : List ℕ → Prop := fun u => u ∈ K ∧ sl_le u (sl_pre f u.length) with hKf
    set good : List ℕ → Prop :=
      fun u => ∀ n, ∃ v, Kf v ∧ u <+: v ∧ n ≤ v.length with hgood
    have hgood_nil : good [] := by
      intro n
      obtain ⟨u, hu, hle⟩ := hf n
      have hlen : u.length = n := by rw [hle.1, sl_pre_length]
      exact ⟨u, ⟨hu, by rw [hlen]; exact hle⟩, List.nil_prefix, hlen.ge⟩
    -- 关键步：好节点有好后继，且后继值不超过 `f` 的对应坐标。
    have step : ∀ u, good u → ∃ m, m ≤ f u.length ∧ good (u ++ [m]) := by
      intro u hu
      by_contra hcon
      push Not at hcon
      -- 每个候选后继的扩张长度有界，取有限多个界的最大值矛盾。
      have hbnd : ∀ m, ∃ N, m ≤ f u.length →
          ∀ v, Kf v → u ++ [m] <+: v → v.length < N := by
        intro m
        by_cases hm : m ≤ f u.length
        · obtain ⟨N, hN⟩ := not_forall.mp (hcon m hm)
          push Not at hN
          exact ⟨N, fun _ v hv hp => hN v hv hp⟩
        · exact ⟨0, fun h => absurd h hm⟩
      choose N hN using hbnd
      obtain ⟨v, hv, hpref, hlen⟩ :=
        hu (max ((Finset.range (f u.length + 1)).sup N) (u.length + 1))
      obtain ⟨w, rfl⟩ := hpref
      obtain ⟨m, w', rfl⟩ : ∃ m w', w = m :: w' := by
        cases w with
        | nil => simp at hlen
        | cons m w' => exact ⟨m, w', rfl⟩
      have hm : m ≤ f u.length := by
        have h1 := hv.2.2 u.length (by simp) (by simp [sl_pre_length])
        simp [sl_pre_getElem] at h1
        exact h1
      have hlt := hN m hm (u ++ m :: w') hv ⟨w', by simp⟩
      have hle : N m ≤ (Finset.range (f u.length + 1)).sup N :=
        Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      have hsup : (Finset.range (f u.length + 1)).sup N ≤ (u ++ m :: w').length :=
        le_trans (le_max_left _ _) hlen
      omega
    have step' : ∀ u, ∃ m, good u → m ≤ f u.length ∧ good (u ++ [m]) := by
      intro u
      by_cases hu : good u
      · obtain ⟨m, hm, hgm⟩ := step u hu
        exact ⟨m, fun _ => ⟨hm, hgm⟩⟩
      · exact ⟨0, fun h => absurd h hu⟩
    choose g hg using step'
    -- 逐级取好后继，得分支 `b`。
    set b : ℕ → ℕ := fun i => g (sl_seq g i) with hb
    have hgood_seq : ∀ n, good (sl_seq g n) := by
      intro n
      induction n with
      | zero => exact hgood_nil
      | succ n ih => exact (hg _ ih).2
    refine ⟨b, fun n => ?_, fun i => ?_⟩
    · -- 初始段 `b↾n` 是好节点，故在 `K` 中。
      obtain ⟨v, hv, hpref, -⟩ := hgood_seq n n
      rw [hb, ← sl_seq_eq_pre]
      exact hK hv.1 hpref
    · have := (hg _ (hgood_seq i)).1
      rwa [sl_seq_length] at this
  · rintro ⟨b, hb, hle⟩ n
    exact ⟨sl_pre b n, hb n, by
      refine ⟨by simp [sl_pre_length], fun i hu hs => ?_⟩
      rw [sl_pre_getElem, sl_pre_getElem]
      exact hle i⟩

/-- `H_b` 是 Hechler 树：后继集为 `{m : b |s| ≤ m}`，余有限。 -/
theorem sl_major_hechler (b : ℕ → ℕ) : sl_hechler (sl_major b) := by
  refine ⟨⟨rfl, fun i hi _ => absurd hi (by simp [sl_pre_length])⟩, ?_, ?_⟩
  · intro s hs t ht
    have htlen : t.length ≤ s.length := by
      obtain ⟨w, rfl⟩ := ht; simp
    have h := sl_le_prefix hs ht
    have heq : (sl_pre b s.length).take t.length = sl_pre b t.length := by
      simp [sl_pre, ← List.map_take, List.take_range, Nat.min_eq_left htlen]
    rwa [heq] at h
  · intro s hs
    apply Set.Finite.subset (Finset.range (b s.length)).finite_toSet
    intro m hm
    simp only [Set.mem_ofPred_eq] at hm
    by_contra hlt
    simp at hlt
    apply hm
    refine ⟨by simp [sl_pre_length], fun i hu hs' => ?_⟩
    rw [sl_pre_getElem]
    by_cases hi : i < s.length
    · have := hs.2 i (by simpa [sl_pre_length] using hi) hi
      rw [sl_pre_getElem] at this
      simpa [List.getElem_append, hi] using this
    · have : i = s.length := by simp at hs'; omega
      subst this
      have h2 : ¬ m < b s.length := Nat.not_lt.mpr hlt
      simpa [List.getElem_append] using h2

/-- `[H_b]` 恰为逐坐标不小于 `b` 的分支。 -/
theorem sl_body_major_iff (b f : ℕ → ℕ) :
    sl_body (sl_major b) f ↔ ∀ i, b i ≤ f i := by
  constructor
  · intro hf i
    have h := (hf (i + 1)).2 i (by simp [sl_pre_length]) (by simp [sl_pre_length])
    rwa [sl_pre_getElem, sl_pre_getElem] at h
  · intro hle n
    refine ⟨by simp [sl_pre_length], fun i hu hs => ?_⟩
    rw [sl_pre_getElem, sl_pre_getElem]
    exact hle i

/-- 每棵无茎 Laver 树都有分支逐坐标不小于 `b`，即落在 `[H_b]` 中。 -/
theorem sl_laver_meets_major {L : Set (List ℕ)} (hL : sl_laver L) (b : ℕ → ℕ) :
    ∃ f, sl_body L f ∧ ∀ i, b i ≤ f i := by
  obtain ⟨hnil, htree, hinf⟩ := hL
  have step : ∀ s, ∃ m, s ∈ L → b s.length ≤ m ∧ s ++ [m] ∈ L := by
    intro s
    by_cases hs : s ∈ L
    · obtain ⟨m, hm, hnot⟩ :=
        (hinf s hs).exists_notMem_finset (Finset.range (b s.length))
      exact ⟨m, fun _ => ⟨Nat.le_of_not_lt (by simpa using hnot), hm⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose g hg using step
  have hmem : ∀ n, sl_seq g n ∈ L := by
    intro n
    induction n with
    | zero => exact hnil
    | succ n ih => exact (hg _ ih).2
  refine ⟨fun i => g (sl_seq g i), fun n => ?_, fun i => ?_⟩
  · rw [← sl_seq_eq_pre]; exact hmem n
  · have := (hg _ (hmem i)).1
    rwa [sl_seq_length] at this

/-- 主结论：`b ∈ [K]` 时没有无茎 Laver 树整体落在 `[T]` 的补集内，
每棵都有分支进入 `[T]`（经 `[H_b] ⊆ [T]`）。 -/
theorem sl_laver_meets_up {K L : Set (List ℕ)} (hK : sl_tree K)
    {b : ℕ → ℕ} (hb : sl_body K b) (hL : sl_laver L) :
    ∃ f, sl_body L f ∧ sl_body (sl_up K) f := by
  obtain ⟨f, hf, hle⟩ := sl_laver_meets_major hL b
  exact ⟨f, hf, (sl_body_up_iff hK f).mpr ⟨b, hb, hle⟩⟩

end Sl
