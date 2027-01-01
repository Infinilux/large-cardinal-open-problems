import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Common

/-!
# translucent 字母自动机的后继查询模拟（原文 §1）

原文：`adjacent-math/translucent-automata/paper/LinearWordRAMMembership.md` §1
「Simulation reduction」。

形式化范围：原文 §1 的模拟正确性。固定确定性 non-returning translucent
有限自动机（nrDFAwtl）与输入词 `w : Fin n → A`，位置保留原编号，
`s : Finset (Fin n)` 为尚未删除的位置集，`h` 为磁头位置（`h = n` 为右端标记）。

* `ta_step`：non-returning 语义的小步扫描——磁头逐格右移，跳过已删位置与
  对当前状态 translucent 的字母；读到第一个可见字母时按 `δ` 转移并删除该位置，
  磁头停在其后；扫到右端时按端标记转移 `δe` 接受/拒绝/以新状态回到开头。
* `ta_sim`：原文的模拟器一步——对每个可见字母查「≥ h 的最小剩余该字母位置」
  （`ta_succ`），取最小者（`ta_query`）；查到则按同一 `δ` 转移、删除、磁头置于其后，
  查不到则按同一 `δe` 处理并回到开头。
* 主定理 `ta_sim_eq_iterate`：模拟器每一步恰是语义扫描的有限步迭代
  （跳过的字母全 translucent，这正是原文的论证）。
* 主定理 `ta_accepts_iff`：模拟器接受 ⟺ 语义接受。
* `ta_repeat_of_segment`：无删除段内在开头重复出现的状态迫使整段周期循环、
  永不接受（原文「starting state at the beginning repeats ⟹ infinite loop」），
  由此每段至多 `|Q| + 1` 次端标记步即删除/停机/被判死循环。

整题其余部分见同目录：`TranslucentBound`（§1 步数界）、
`TranslucentTable`（§2 分块掩码/查表）、`TranslucentDSU`（§3–§4 并查集
后继不变量与秩摊还）、`TranslucentMain`（组装：`O(n)` 字操作、
`O(n)` 字内存、`O(n log n)` log-cost）、`TranslucentNondet`（非确定推广的
有界接受分支）。`τ` 以 `Bool` 编码（translucent 与否可判定），
全文件无 `sorry`、无 `noncomputable` 实例。
-/

namespace Ta

variable {A Q : Type*}

/-- 确定性 nrDFAwtl：`τ q a = true` 表示字母 `a` 对状态 `q` translucent（跳过）；
`δ` 为读字母转移（`none` 即拒绝）；`δe` 为右端标记转移：
`none` 拒绝，`some (inl b)` 以 `b` 停机，`some (inr q')` 以 `q'` 回到开头继续。 -/
structure Ta_Machine (A Q : Type*) where
  τ : Q → A → Bool
  δ : Q → A → Option Q
  δe : Q → Option (Bool ⊕ Q)

variable (M : Ta_Machine A Q) {n : ℕ} (w : Fin n → A)

/-- 配置：运行中（状态、剩余位置集、磁头位置）或已停机（接受与否）。 -/
inductive Ta_Cfg (Q : Type*) (n : ℕ) where
  | run (q : Q) (s : Finset (Fin n)) (h : ℕ)
  | halt (b : Bool)

/-- 右端标记一步：语义与模拟器共用。 -/
def ta_end (q : Q) (s : Finset (Fin n)) : Ta_Cfg Q n :=
  match M.δe q with
  | none => .halt false
  | some (.inl b) => .halt b
  | some (.inr q') => .run q' s 0

/-- 读到位置 `x` 的可见字母一步：语义与模拟器共用。 -/
def ta_read (q : Q) (s : Finset (Fin n)) (x : Fin n) : Ta_Cfg Q n :=
  match M.δ q (w x) with
  | none => .halt false
  | some q' => .run q' (s.erase x) (x.val + 1)

/-- non-returning 语义小步：逐格右扫，跳过已删/translucent，读第一个可见字母。 -/
def ta_step : Ta_Cfg Q n → Ta_Cfg Q n
  | .halt b => .halt b
  | .run q s h =>
    if hh : h < n then
      let x : Fin n := ⟨h, hh⟩
      if x ∈ s ∧ M.τ q (w x) = false then ta_read M w q s x
      else .run q s (h + 1)
    else ta_end M q s

/-- 候选位置集：剩余、≥ h、对 `q` 可见。 -/
def ta_cand (q : Q) (s : Finset (Fin n)) (h : ℕ) : Finset (Fin n) :=
  s.filter fun x => h ≤ x.val ∧ M.τ q (w x) = false

/-- 原文的后继查询结果：候选位置的最小者，无候选为 `none`。 -/
def ta_query (q : Q) (s : Finset (Fin n)) (h : ℕ) : Option (Fin n) :=
  if hc : (ta_cand M w q s h).Nonempty then some ((ta_cand M w q s h).min' hc) else none

/-- 单字母后继查询：≥ h 的最小剩余 `a` 位置（原文对每个可见字母各查一次）。 -/
def ta_succ [DecidableEq A] (s : Finset (Fin n)) (h : ℕ) (a : A) : Option (Fin n) :=
  if hc : (s.filter fun x => h ≤ x.val ∧ w x = a).Nonempty
  then some ((s.filter fun x => h ≤ x.val ∧ w x = a).min' hc) else none

/-- 模拟器一步：查后继，查到读之，查不到走端标记。 -/
def ta_sim : Ta_Cfg Q n → Ta_Cfg Q n
  | .halt b => .halt b
  | .run q s h =>
    match ta_query M w q s h with
    | some x => ta_read M w q s x
    | none => ta_end M q s

/-- 配置合法：磁头不越过右端标记（停机配置恒合法）。 -/
def ta_ok : Ta_Cfg Q n → Prop
  | .halt _ => True
  | .run _ _ h => h ≤ n

@[simp] theorem ta_ok_run {q : Q} {s : Finset (Fin n)} {h : ℕ} :
    ta_ok (.run q s h : Ta_Cfg Q n) ↔ h ≤ n := Iff.rfl

@[simp] theorem ta_ok_halt {b : Bool} : ta_ok (.halt b : Ta_Cfg Q n) ↔ True := Iff.rfl

/-! ## 查询刻画：取最小即第一个可见位置 -/

theorem ta_query_eq_some_iff {q : Q} {s : Finset (Fin n)} {h : ℕ} {x : Fin n} :
    ta_query M w q s h = some x ↔
      x ∈ s ∧ h ≤ x.val ∧ M.τ q (w x) = false ∧
        ∀ y ∈ s, h ≤ y.val → M.τ q (w y) = false → x ≤ y := by
  unfold ta_query ta_cand
  split_ifs with hc
  · constructor
    · intro hx
      have hm := Finset.min'_mem _ hc
      rw [Finset.mem_filter] at hm
      simp only [Option.some.injEq] at hx
      subst hx
      exact ⟨hm.1, hm.2.1, hm.2.2, fun y hy hyh hyv =>
        Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy, hyh, hyv⟩)⟩
    · rintro ⟨hx, hxh, hxv, hmin⟩
      have hmem : x ∈ s.filter (fun x => h ≤ x.val ∧ M.τ q (w x) = false) :=
        Finset.mem_filter.mpr ⟨hx, hxh, hxv⟩
      have h1 := Finset.min'_le _ x hmem
      have h2 := hmin _ (Finset.mem_filter.mp (Finset.min'_mem _ hc)).1
        (Finset.mem_filter.mp (Finset.min'_mem _ hc)).2.1
        (Finset.mem_filter.mp (Finset.min'_mem _ hc)).2.2
      exact congrArg some (le_antisymm h1 h2)
  · constructor
    · intro hx; cases hx
    · rintro ⟨hx, hxh, hxv, -⟩
      exact absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hxh, hxv⟩⟩ hc

theorem ta_query_eq_none_iff {q : Q} {s : Finset (Fin n)} {h : ℕ} :
    ta_query M w q s h = none ↔ ∀ y ∈ s, h ≤ y.val → M.τ q (w y) = true := by
  unfold ta_query ta_cand
  split_ifs with hc
  · constructor
    · intro hx; cases hx
    · intro hall
      obtain ⟨y, hy⟩ := hc
      rw [Finset.mem_filter] at hy
      rw [hall y hy.1 hy.2.1] at hy
      cases hy.2.2
  · constructor
    · intro _ y hy hyh
      by_contra hv
      exact hc ⟨y, Finset.mem_filter.mpr ⟨hy, hyh, Bool.eq_false_iff.mpr (by simpa using hv)⟩⟩
    · intro _; rfl

/-- 原文「对每个可见字母查后继再取最小」：查询结果是其字母的后继，
且不超过每个可见字母的后继；任一可见字母有后继则查询必有结果。 -/
theorem ta_query_min_succ [DecidableEq A] {q : Q} {s : Finset (Fin n)} {h : ℕ} {x : Fin n}
    (hx : ta_query M w q s h = some x) :
    ta_succ w s h (w x) = some x ∧
      ∀ a, M.τ q a = false → ∀ y, ta_succ w s h a = some y → x ≤ y := by
  rw [ta_query_eq_some_iff] at hx
  obtain ⟨hxs, hxh, hxv, hmin⟩ := hx
  constructor
  · unfold ta_succ
    split_ifs with hc
    · congr 1
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hxs, hxh, rfl⟩)
      · have hm := Finset.min'_mem _ hc
        rw [Finset.mem_filter] at hm
        exact hmin _ hm.1 hm.2.1 (by rw [hm.2.2]; exact hxv)
    · exact absurd ⟨x, Finset.mem_filter.mpr ⟨hxs, hxh, rfl⟩⟩ hc
  · intro a ha y hy
    unfold ta_succ at hy
    split_ifs at hy with hc
    · have hm := Finset.min'_mem _ hc
      rw [Finset.mem_filter] at hm
      have hle := hmin _ hm.1 hm.2.1 (by rw [hm.2.2]; exact ha)
      obtain rfl : y = {x ∈ s | h ≤ x.val ∧ w x = a}.min' hc := by
        exact (Option.some.inj hy).symm
      exact hle

/-! ## 扫描跳过：translucent 段上语义只是磁头右移 -/

/-- 若 `[h, h+d)` 内剩余位置全 translucent（或已删），语义扫 `d` 步只是磁头右移 `d`。 -/
theorem ta_step_iterate_skip {q : Q} {s : Finset (Fin n)} :
    ∀ (d h : ℕ), h + d ≤ n →
      (∀ y ∈ s, h ≤ y.val → y.val < h + d → M.τ q (w y) = true) →
      (ta_step M w)^[d] (.run q s h) = .run q s (h + d) := by
  intro d
  induction d with
  | zero => intro h _ _; simp
  | succ d ih =>
    intro h hle hskip
    have h1 : ta_step M w (.run q s h) = .run q s (h + 1) := by
      simp only [ta_step]
      split_ifs with hh hc
      · exfalso
        have := hskip ⟨h, hh⟩ hc.1 le_rfl (by simp)
        rw [this] at hc
        cases hc.2
      · rfl
      · omega
    rw [Function.iterate_succ_apply, h1, ih (h + 1) (by omega)
      (fun y hy hy1 hy2 => hskip y hy (by omega) (by omega))]
    rw [show h + 1 + d = h + (d + 1) by omega]

/-- 合法性在语义步下保持。 -/
theorem ta_ok_step {c : Ta_Cfg Q n} (hc : ta_ok c) : ta_ok (ta_step M w c) := by
  cases c with
  | halt b => trivial
  | run q s h =>
    simp only [ta_step]
    split_ifs with hh hc'
    · unfold ta_read
      cases hδ : M.δ q (w ⟨h, hh⟩) with
      | none => trivial
      | some q' => simp only [ta_ok_run]; omega
    · simp only [ta_ok_run]; omega
    · unfold ta_end
      cases hδe : M.δe q with
      | none => trivial
      | some e => cases e with
        | inl b => trivial
        | inr q' => simp only [ta_ok_run]; omega

/-- 合法性在模拟步下保持。 -/
theorem ta_ok_sim {c : Ta_Cfg Q n} (hc : ta_ok c) : ta_ok (ta_sim M w c) := by
  cases c with
  | halt b => trivial
  | run q s h =>
    simp only [ta_sim]
    cases hq : ta_query M w q s h with
    | none =>
      unfold ta_end
      cases hδe : M.δe q with
      | none => simp [ta_ok]
      | some e => cases e with
        | inl b => simp [ta_ok]
        | inr q' => simp only [ta_ok_run]; omega
    | some x =>
      unfold ta_read
      cases hδ : M.δ q (w x) with
      | none => simp [ta_ok, hδ]
      | some q' => simp only [hδ, ta_ok_run]; have := x.isLt; omega

/-! ## 主定理：模拟步 = 语义有限步 -/

/-- 原文 §1 核心：合法运行配置上，模拟器一步恰等于语义扫描的 `k ≥ 1` 步——
查到位置则跳过其前全 translucent 的一段再读之，查不到则扫到右端再走端标记。 -/
theorem ta_sim_eq_iterate {q : Q} {s : Finset (Fin n)} {h : ℕ} (hh : h ≤ n) :
    ∃ k, 1 ≤ k ∧ (ta_step M w)^[k] (.run q s h) = ta_sim M w (.run q s h) := by
  cases hq : ta_query M w q s h with
  | some x =>
    have hq0 := hq
    rw [ta_query_eq_some_iff] at hq
    obtain ⟨hxs, hxh, hxv, hmin⟩ := hq
    refine ⟨x.val - h + 1, by omega, ?_⟩
    have hskip : (ta_step M w)^[x.val - h] (.run q s h) = .run q s x.val := by
      have := ta_step_iterate_skip M w (x.val - h) h (by omega) (fun y hy hy1 hy2 => by
        by_contra hv
        have hv' : M.τ q (w y) = false := Bool.eq_false_iff.mpr (by simpa using hv)
        have := hmin y hy hy1 hv'
        simp only [Fin.le_iff_val_le_val] at this
        omega)
      rwa [Nat.add_sub_cancel' hxh] at this
    have hread : ta_step M w (.run q s x.val) = ta_read M w q s x := by
      simp only [ta_step]
      split_ifs with hh hc
      · simp only [Fin.eta]
      · exact absurd ⟨hxs, hxv⟩ hc
      · exact absurd x.isLt hh
    rw [Function.iterate_succ_apply', hskip, hread]
    simp only [ta_sim, hq0]
  | none =>
    have hq0 := hq
    rw [ta_query_eq_none_iff] at hq
    refine ⟨n - h + 1, by omega, ?_⟩
    have hskip : (ta_step M w)^[n - h] (.run q s h) = .run q s n := by
      have := ta_step_iterate_skip M w (n - h) h (by omega)
        (fun y hy hy1 _ => hq y hy hy1)
      rwa [Nat.add_sub_cancel' hh] at this
    have hend : ta_step M w (.run q s n) = ta_end M q s := by
      simp only [ta_step]
      split_ifs with hh hc
      · omega
      · omega
      · rfl
    rw [Function.iterate_succ_apply', hskip, hend]
    simp only [ta_sim, hq0]

/-- 停机配置在语义下不动。 -/
theorem ta_step_halt (b : Bool) : ta_step M w (.halt b : Ta_Cfg Q n) = .halt b := rfl

/-- 停机配置在模拟器下不动。 -/
theorem ta_sim_halt (b : Bool) : ta_sim M w (.halt b : Ta_Cfg Q n) = .halt b := rfl

theorem ta_step_iterate_halt (b : Bool) (k : ℕ) :
    (ta_step M w)^[k] (.halt b : Ta_Cfg Q n) = .halt b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, ta_step_halt]

/-! ## 接受等价 -/

/-- 语义接受：有限步到达接受停机。 -/
def ta_accepts_sem (c : Ta_Cfg Q n) : Prop := ∃ k, (ta_step M w)^[k] c = .halt true

/-- 模拟器接受：有限步到达接受停机。 -/
def ta_accepts_sim (c : Ta_Cfg Q n) : Prop := ∃ k, (ta_sim M w)^[k] c = .halt true

/-- 主定理：合法配置上模拟器接受 ⟺ 语义接受。 -/
theorem ta_accepts_iff {c : Ta_Cfg Q n} (hc : ta_ok c) :
    ta_accepts_sim M w c ↔ ta_accepts_sem M w c := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing c with
    | zero => exact ⟨0, hk⟩
    | succ k ih =>
      cases c with
      | halt b =>
        rw [Function.iterate_succ_apply, ta_sim_halt] at hk
        exact ih trivial hk
      | run q s h =>
        obtain ⟨K, -, hK⟩ := ta_sim_eq_iterate M w hc
        obtain ⟨j, hj⟩ := ih (ta_ok_sim M w hc) hk
        exact ⟨K + j, by rw [Nat.add_comm K j, Function.iterate_add_apply, hK]; exact hj⟩
  · rintro ⟨k, hk⟩
    induction k using Nat.strong_induction_on generalizing c with
    | _ k ih =>
      cases c with
      | halt b =>
        rw [ta_step_iterate_halt] at hk
        cases hk
        exact ⟨0, rfl⟩
      | run q s h =>
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 :=
          ⟨k - 1, by cases k with | zero => cases hk | succ k' => simp⟩
        obtain ⟨K, hK1, hK⟩ := ta_sim_eq_iterate M w hc
        by_cases hle : K ≤ k' + 1
        · obtain ⟨m, hm⟩ := ih (k' + 1 - K) (by omega) (ta_ok_sim M w hc)
            (c := ta_sim M w (.run q s h)) (by
              rw [← hK, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]; exact hk)
          exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
        · refine ⟨1, ?_⟩
          rw [Function.iterate_one, ← hK]
          have hdecomp : (ta_step M w)^[K] (.run q s h)
              = (ta_step M w)^[K - (k' + 1)] ((ta_step M w)^[k' + 1] (.run q s h)) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
          rw [hdecomp, hk, ta_step_iterate_halt]

/-! ## 无删除段的状态重复 ⟹ 死循环 -/

/-- 确定性迭代的周期性：`f^[i] c = f^[j] c`（`i < j`）则轨道含于前 `j` 个配置。 -/
theorem ta_orbit_periodic {α : Type*} {f : α → α} {c : α} {i j : ℕ} (hij : i < j)
    (hrep : f^[i] c = f^[j] c) : ∀ t, ∃ r < j, f^[t] c = f^[r] c := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < j
    · exact ⟨t, ht, rfl⟩
    · have hstep : f^[t] c = f^[t - (j - i)] c := by
        conv_lhs => rw [show t = (t - (j - i) - i) + j by omega]
        rw [Function.iterate_add_apply, ← hrep, ← Function.iterate_add_apply]
        congr 1; omega
      obtain ⟨r, hr, hrr⟩ := ih (t - (j - i)) (by omega)
      exact ⟨r, hr, hstep.trans hrr⟩

/-- 原文的死循环判据：无删除段内段首配置 `(q_t, s, 0)` 连续出现 `|Q| + 1` 次
（`t = 0, …, |Q|`，`s` 不变即段内无删除），则某两段首状态重复，
整条轨道周期循环、永不接受。故每段至多 `|Q| + 1` 次端标记步。 -/
theorem ta_repeat_of_segment [Fintype Q] {s : Finset (Fin n)} {c : Ta_Cfg Q n}
    (hseg : ∀ t ≤ Fintype.card Q, ∃ q, (ta_sim M w)^[t] c = .run q s 0) :
    ¬ ta_accepts_sim M w c := by
  -- 段首状态序列
  choose f hf using fun t (ht : t ≤ Fintype.card Q) => hseg t ht
  -- 鸽巢：|Q|+1 个状态必有重复
  have hcard : Fintype.card (Fin (Fintype.card Q + 1)) > Fintype.card Q := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card Q + 1) => f t.val (by omega)) hcard
  wlog hlt : i.val < j.val generalizing i j with H
  · exact H j i (Ne.symm hij) hfeq.symm (by omega)
  have hrep : (ta_sim M w)^[i.val] c = (ta_sim M w)^[j.val] c := by
    rw [hf i.val (by omega), hf j.val (by omega), hfeq]
  rintro ⟨k, hk⟩
  obtain ⟨r, hr, hrr⟩ := ta_orbit_periodic hlt hrep k
  rw [hrr, hf r (by omega)] at hk
  cases hk

end Ta
