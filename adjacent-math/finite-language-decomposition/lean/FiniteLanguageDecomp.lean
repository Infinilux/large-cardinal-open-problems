import Mathlib.Tactic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# 有限语言的交分解与无穷因子

原文：`adjacent-math/finite-language-decomposition/paper/InfiniteFactors.md`
（Berry–Héam–Jecker, CONCUR 2026, §7 问题的肯定回答）。

定理：字母表非空有限。单点语言 `{w}` 交可分解（有限个严格更小的
完备 DFA 语言之交）当且仅当 `w` 使用至少两个不同字母；此时每个严格
更小交分解的每个因子都是无穷语言。

形式化范围：定理全文。完备 DFA 编码为任意有限状态类型上的
`fld_Dfa`（转移函数全定义即完备），状态数取 `Fintype.card`；
`{w}` 的最小完备 DFA 状态数证明为 `|w| + 2`（原文前缀链加死状态）。
证明完全按原文路线：有限语言含 `w` 则至少 `|w|+2` 状态（前缀状态
加一步的鸽巢泵引理）；`w` 含两字母时用散子词自动机 `B`（`|w|+1`
状态）与逐字母计数自动机 `C_a`（`#_a(w)+2 ≤ |w|+1` 状态）作交；
`w = a^n` 时每个至多 `|w|+1` 状态的因子在 `a` 轨道上周期，
有限族在共同倍数处同时接受更长的词（原文取 lcm，此处取乘积，
同为公倍数）。
-/

namespace Fld

variable {α : Type} [DecidableEq α]

/-- 完备 DFA：状态类型 `Q`，转移全定义。 -/
structure fld_Dfa (α Q : Type) where
  start : Q
  step : Q → α → Q
  final : Q → Bool

/-- 从状态 `q` 读词 `u` 到达的状态。 -/
def fld_run {Q : Type} (D : fld_Dfa α Q) : Q → List α → Q
  | q, [] => q
  | q, c :: u => fld_run D (D.step q c) u

theorem fld_run_append {Q : Type} (D : fld_Dfa α Q) (q : Q) (u v : List α) :
    fld_run D q (u ++ v) = fld_run D (fld_run D q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons c u ih => simpa [fld_run] using ih (D.step q c)

/-- `D` 接受 `u`。 -/
def fld_Dfa.accepts {Q : Type} (D : fld_Dfa α Q) (u : List α) : Prop :=
  D.final (fld_run D D.start u) = true

/-- `D` 的语言。 -/
def fld_Dfa.lang {Q : Type} (D : fld_Dfa α Q) : Set (List α) :=
  {u | D.accepts u}

/-- 接受任意长词（语言无穷的可用形式）。 -/
def fld_Unbounded {Q : Type} (D : fld_Dfa α Q) : Prop :=
  ∀ N : ℕ, ∃ u, D.accepts u ∧ N < u.length

/-- 词段的 `k` 次重复。 -/
def fld_rep (seg : List α) : ℕ → List α
  | 0 => []
  | k + 1 => seg ++ fld_rep seg k

theorem fld_rep_length (seg : List α) (k : ℕ) :
    (fld_rep seg k).length = k * seg.length := by
  induction k with
  | zero => simp [fld_rep]
  | succ k ih => simp [fld_rep, ih, Nat.succ_mul, Nat.add_comm]

/-- 泵引理：接受路径上有非空环则语言无界。 -/
theorem fld_pump {Q : Type} (D : fld_Dfa α Q) {u seg suf : List α}
    (hseg : seg ≠ [])
    (hloop : fld_run D (fld_run D D.start u) seg = fld_run D D.start u)
    (hacc : D.accepts (u ++ suf)) : fld_Unbounded D := by
  have hrep : ∀ k, fld_run D (fld_run D D.start u) (fld_rep seg k)
      = fld_run D D.start u := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show fld_run D (fld_run D D.start u) (seg ++ fld_rep seg k) = _
      rw [fld_run_append, hloop, ih]
  intro N
  refine ⟨u ++ fld_rep seg (N + 1) ++ suf, ?_, ?_⟩
  · unfold fld_Dfa.accepts at *
    rw [List.append_assoc, fld_run_append, fld_run_append, hrep,
      ← fld_run_append]
    exact hacc
  · have h1 : 0 < seg.length := List.length_pos_of_ne_nil hseg
    have h2 : N + 1 ≤ (N + 1) * seg.length :=
      Nat.le_mul_of_pos_right _ h1
    simp [fld_rep_length]
    omega

/-- 原文下界：状态数 `< |w| + 2` 且接受 `w` 的完备 DFA 语言无界。
前缀状态 `q_0, …, q_n` 与 `q_n` 读任一字母的后继共 `n + 2` 个值，
鸽巢给出接受路径上的非空环。 -/
theorem fld_unbounded_of_lt [Nonempty α] {Q : Type} [Fintype Q]
    (D : fld_Dfa α Q) {w : List α}
    (hcard : Fintype.card Q < w.length + 2) (hacc : D.accepts w) :
    fld_Unbounded D := by
  obtain ⟨x⟩ := ‹Nonempty α›
  set n := w.length with hn
  set f : Fin (n + 2) → Q := fun i =>
    if i.val ≤ n then fld_run D D.start (w.take i.val)
    else D.step (fld_run D D.start w) x with hf
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_fin]; exact hcard)
  -- 不妨 `i < j`
  wlog hlt : i.val < j.val generalizing i j with H
  · exact H j i (Ne.symm hij) hfeq.symm (by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega)
  have hi : i.val ≤ n := by omega
  have hfi : f i = fld_run D D.start (w.take i.val) := by
    simp [hf, hi]
  by_cases hj : j.val ≤ n
  · -- 环在前缀状态之间
    have hfj : f j = fld_run D D.start (w.take j.val) := by simp [hf, hj]
    rw [hfi, hfj] at hfeq
    apply fld_pump D (u := w.take i.val)
      (seg := (w.drop i.val).take (j.val - i.val)) (suf := w.drop i.val)
    · intro hseg
      have : ((w.drop i.val).take (j.val - i.val)).length = 0 := by
        rw [hseg]; rfl
      simp [List.length_take, List.length_drop] at this
      omega
    · have htake : w.take i.val ++ (w.drop i.val).take (j.val - i.val)
          = w.take j.val := by
        conv_rhs => rw [← List.take_append_drop i.val (w.take j.val)]
        rw [List.take_take, min_eq_left hlt.le, List.drop_take]
      rw [← fld_run_append, htake]
      exact hfeq.symm
    · rwa [List.take_append_drop]
  · -- 环经 `q_n` 的一步后继
    have hj' : j.val = n + 1 := by
      have := j.isLt; omega
    have hfj : f j = D.step (fld_run D D.start w) x := by
      simp [hf, hj]
    rw [hfi, hfj] at hfeq
    apply fld_pump D (u := w) (seg := x :: w.drop i.val) (suf := [])
    · simp
    · show fld_run D (fld_run D D.start w) (x :: w.drop i.val) = _
      simp only [fld_run]
      rw [← hfeq, ← fld_run_append, List.take_append_drop]
    · simpa using hacc

/-- 无界语言不是有限集。 -/
theorem fld_not_finite_of_unbounded {Q : Type} {D : fld_Dfa α Q}
    (h : fld_Unbounded D) : ¬ D.lang.Finite := by
  intro hf
  obtain ⟨N, hN⟩ : ∃ N, ∀ u ∈ D.lang, u.length ≤ N := by
    obtain ⟨N, hN⟩ := (hf.image List.length).bddAbove
    exact ⟨N, fun u hu => hN ⟨u, hu, rfl⟩⟩
  obtain ⟨u, hu, hl⟩ := h N
  have := hN u hu
  omega

/-- 因子无穷性（原文结论的单因子形式）：状态数严格小于 `|w| + 2`
且接受 `w` 的完备 DFA 语言无穷。 -/
theorem fld_factor_infinite [Nonempty α] {Q : Type} [Fintype Q]
    (D : fld_Dfa α Q) {w : List α}
    (hcard : Fintype.card Q < w.length + 2) (hacc : D.accepts w) :
    ¬ D.lang.Finite :=
  fld_not_finite_of_unbounded (fld_unbounded_of_lt D hcard hacc)

/-- 单点 `{w}` 的前缀链加死状态自动机，共 `|w| + 2` 状态。 -/
def fld_single (w : List α) : fld_Dfa α (Option (Fin (w.length + 1))) where
  start := some ⟨0, Nat.zero_lt_succ _⟩
  step q c := match q with
    | none => none
    | some i =>
      if h : w[i.val]? = some c then
        some ⟨i.val + 1, by
          have hi : i.val < w.length := by
            by_contra hc
            rw [List.getElem?_eq_none (by omega)] at h
            simp at h
          omega⟩
      else none
  final q := decide (q = some ⟨w.length, Nat.lt_succ_self _⟩)

theorem fld_single_run_none (w : List α) (u : List α) :
    fld_run (fld_single w) none u = none := by
  induction u with
  | nil => rfl
  | cons c u ih => simpa [fld_run, fld_single] using ih

/-- 沿 `w` 的后缀读下去到达接受状态。 -/
theorem fld_single_run_drop (w : List α) :
    ∀ k i (hi : i + k = w.length),
      fld_run (fld_single w) (some ⟨i, by omega⟩) (w.drop i)
        = some ⟨w.length, Nat.lt_succ_self _⟩ := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have : i = w.length := by omega
    subst this
    simp [fld_run]
  | succ k ih =>
    intro i hi
    have hilt : i < w.length := by omega
    rw [List.drop_eq_getElem_cons hilt]
    show fld_run (fld_single w)
      ((fld_single w).step (some ⟨i, by omega⟩) w[i]) (w.drop (i + 1)) = _
    have hstep : (fld_single w).step (some ⟨i, by omega⟩) w[i]
        = some ⟨i + 1, by omega⟩ := by
      simp [fld_single, List.getElem?_eq_getElem hilt]
    rw [hstep]
    exact ih (i + 1) (by omega)

/-- 到达接受状态的词恰为 `w` 的相应后缀。 -/
theorem fld_single_eq_of_run (w : List α) :
    ∀ (u : List α) (i : ℕ) (hi : i ≤ w.length),
      fld_run (fld_single w) (some ⟨i, by omega⟩) u
        = some ⟨w.length, Nat.lt_succ_self _⟩ →
      i + u.length = w.length ∧ u = w.drop i := by
  intro u
  induction u with
  | nil =>
    intro i _ h
    simp only [fld_run, Option.some_inj, Fin.mk.injEq] at h
    refine ⟨by simp [h], ?_⟩
    subst h
    simp
  | cons c u ih =>
    intro i _ h
    simp only [fld_run] at h
    by_cases hc : w[i]? = some c
    · have hilt : i < w.length := by
        by_contra hcon
        rw [List.getElem?_eq_none (by omega)] at hc
        simp at hc
      have hci : c = w[i] := by
        rw [List.getElem?_eq_getElem hilt] at hc
        exact (Option.some_inj.mp hc).symm
      have hstep : (fld_single w).step (some ⟨i, by omega⟩) c
          = some ⟨i + 1, by omega⟩ := by simp [fld_single, hc]
      rw [hstep] at h
      obtain ⟨h1, h2⟩ := ih (i + 1) (by omega) h
      refine ⟨by simp; omega, ?_⟩
      rw [List.drop_eq_getElem_cons hilt, ← hci, h2]
    · have hstep : (fld_single w).step (some ⟨i, by omega⟩) c = none := by
        simp [fld_single, hc]
      rw [hstep, fld_single_run_none] at h
      simp at h

theorem fld_single_lang (w : List α) : (fld_single w).lang = {w} := by
  ext u
  simp only [fld_Dfa.lang, fld_Dfa.accepts, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · intro h
    have hrun : fld_run (fld_single w) (fld_single w).start u
        = some ⟨w.length, Nat.lt_succ_self _⟩ := by
      simpa [fld_single] using h
    exact (fld_single_eq_of_run w u 0 (Nat.zero_le _) hrun).2
  · intro h
    subst h
    have hrun := fld_single_run_drop u u.length 0 (by simp)
    have hrun' : fld_run (fld_single u) (fld_single u).start u
        = some ⟨u.length, Nat.lt_succ_self _⟩ := by
      simpa [fld_single] using hrun
    rw [hrun']
    simp [fld_single]

/-- `{w}` 的最小完备 DFA 状态数。 -/
noncomputable def fld_minStates (w : List α) : ℕ :=
  sInf {s | ∃ (Q : Type) (_ : Fintype Q) (D : fld_Dfa α Q),
    Fintype.card Q = s ∧ D.lang = {w}}

/-- 原文：`{w}` 的最小完备 DFA 有 `|w| + 2` 状态。 -/
theorem fld_minStates_eq [Nonempty α] (w : List α) :
    fld_minStates w = w.length + 2 := by
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨Option (Fin (w.length + 1)), inferInstance, fld_single w,
      by simp, fld_single_lang w⟩
  · apply le_csInf
    · exact ⟨w.length + 2, Option (Fin (w.length + 1)), inferInstance,
        fld_single w, by simp, fld_single_lang w⟩
    · rintro s ⟨Q, inst, D, hcard, hlang⟩
      by_contra hlt
      push_neg at hlt
      have hacc : D.accepts w := by
        have : w ∈ D.lang := by rw [hlang]; rfl
        exact this
      have hunb := fld_unbounded_of_lt D (by rw [hcard]; exact hlt) hacc
      obtain ⟨u, hu, hl⟩ := hunb w.length
      have : u ∈ D.lang := hu
      rw [hlang] at this
      simp only [Set.mem_singleton_iff] at this
      rw [this] at hl
      exact lt_irrefl _ hl

/-- 散子词自动机 `B`：贪心匹配 `w` 的前缀，共 `|w| + 1` 状态。 -/
def fld_subseq (w : List α) : fld_Dfa α (Fin (w.length + 1)) where
  start := ⟨0, Nat.zero_lt_succ _⟩
  step i c :=
    if h : w[i.val]? = some c then
      ⟨i.val + 1, by
        have hi : i.val < w.length := by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at h
          simp at h
        omega⟩
    else i
  final i := decide (i.val = w.length)

theorem fld_subseq_run_le (w : List α) :
    ∀ (u : List α) (i : Fin (w.length + 1)),
      (fld_run (fld_subseq w) i u).val ≤ i.val + u.length := by
  intro u
  induction u with
  | nil => intro i; simp [fld_run]
  | cons c u ih =>
    intro i
    show (fld_run (fld_subseq w) ((fld_subseq w).step i c) u).val ≤ _
    have hstep : ((fld_subseq w).step i c).val ≤ i.val + 1 := by
      by_cases hc : w[i.val]? = some c <;> simp [fld_subseq, hc]
    have := ih ((fld_subseq w).step i c)
    simp only [List.length_cons]
    omega

theorem fld_subseq_run_drop (w : List α) :
    ∀ k i (hi : i + k = w.length),
      fld_run (fld_subseq w) ⟨i, by omega⟩ (w.drop i)
        = ⟨w.length, Nat.lt_succ_self _⟩ := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have : i = w.length := by omega
    subst this
    simp [fld_run]
  | succ k ih =>
    intro i hi
    have hilt : i < w.length := by omega
    rw [List.drop_eq_getElem_cons hilt]
    show fld_run (fld_subseq w)
      ((fld_subseq w).step ⟨i, by omega⟩ w[i]) (w.drop (i + 1)) = _
    have hstep : (fld_subseq w).step ⟨i, by omega⟩ w[i]
        = ⟨i + 1, by omega⟩ := by
      simp [fld_subseq, List.getElem?_eq_getElem hilt]
    rw [hstep]
    exact ih (i + 1) (by omega)

/-- 长度恰为 `|w|` 且被 `B` 接受的词就是 `w`（每步必须推进）。 -/
theorem fld_subseq_eq_of_run (w : List α) :
    ∀ (u : List α) (i : ℕ) (hi : i + u.length = w.length),
      fld_run (fld_subseq w) ⟨i, by omega⟩ u
        = ⟨w.length, Nat.lt_succ_self _⟩ →
      u = w.drop i := by
  intro u
  induction u with
  | nil =>
    intro i hi _
    have : i = w.length := by simpa using hi
    rw [this]
    simp
  | cons c u ih =>
    intro i hi h
    have hilt : i < w.length := by
      simp only [List.length_cons] at hi; omega
    simp only [fld_run] at h
    by_cases hc : w[i]? = some c
    · have hci : c = w[i] := by
        rw [List.getElem?_eq_getElem hilt] at hc
        exact (Option.some_inj.mp hc).symm
      have hstep : (fld_subseq w).step ⟨i, by omega⟩ c
          = ⟨i + 1, by omega⟩ := by simp [fld_subseq, hc]
      rw [hstep] at h
      have := ih (i + 1) (by simp only [List.length_cons] at hi; omega) h
      rw [List.drop_eq_getElem_cons hilt, ← hci, this]
    · have hstep : (fld_subseq w).step ⟨i, by omega⟩ c = ⟨i, by omega⟩ := by
        simp [fld_subseq, hc]
      rw [hstep] at h
      have hle := fld_subseq_run_le w u ⟨i, by omega⟩
      rw [h] at hle
      simp only [List.length_cons] at hi
      simp at hle
      omega

/-- 计数自动机 `C_a`：数 `a` 的个数并溢出，共 `#_a(w) + 2` 状态。 -/
def fld_count (w : List α) (a : α) : fld_Dfa α (Fin (w.count a + 2)) where
  start := ⟨0, Nat.zero_lt_succ _⟩
  step i c :=
    if c = a then ⟨min (i.val + 1) (w.count a + 1), by omega⟩ else i
  final i := decide (i.val = w.count a)

theorem fld_count_run (w : List α) (a : α) :
    ∀ (u : List α) (i : Fin (w.count a + 2)),
      fld_run (fld_count w a) i u
        = ⟨min (i.val + u.count a) (w.count a + 1), by omega⟩ := by
  intro u
  induction u with
  | nil =>
    intro i
    apply Fin.ext
    simp only [fld_run, List.count_nil, add_zero]
    have := i.isLt
    omega
  | cons c u ih =>
    intro i
    show fld_run (fld_count w a) ((fld_count w a).step i c) u = _
    by_cases hc : c = a
    · subst hc
      have hstep : (fld_count w c).step i c
          = ⟨min (i.val + 1) (w.count c + 1), by omega⟩ := by
        simp [fld_count]
      rw [hstep, ih]
      apply Fin.ext
      simp only [List.count_cons_self]
      omega
    · have hstep : (fld_count w a).step i c = i := by
        simp [fld_count, hc]
      rw [hstep, ih]
      apply Fin.ext
      have hcount : (c :: u).count a = u.count a := by
        simp [List.count_cons, hc]
      change min (i.val + u.count a) (w.count a + 1)
        = min (i.val + (c :: u).count a) (w.count a + 1)
      rw [hcount]

theorem fld_count_accepts (w : List α) (a : α) (u : List α) :
    (fld_count w a).accepts u ↔ u.count a = w.count a := by
  unfold fld_Dfa.accepts
  rw [show (fld_count w a).start = ⟨0, Nat.zero_lt_succ _⟩ from rfl,
    fld_count_run]
  simp [fld_count]
  omega

/-- 各字母计数之和为词长。 -/
theorem fld_sum_count [Fintype α] (u : List α) :
    ∑ a, u.count a = u.length := by
  induction u with
  | nil => simp
  | cons c u ih =>
    have h : ∀ a, (c :: u).count a
        = u.count a + (if c = a then 1 else 0) := by
      intro a
      by_cases hc : c = a
      · subst hc; simp
      · simp [List.count_cons_of_ne (Ne.symm hc), hc]
    rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_add_distrib, ih]
    simp

/-- `w` 中有异于 `a` 的字母则 `a` 的计数严格小于词长。 -/
theorem fld_count_lt_length {w : List α} {a b : α}
    (hb : b ∈ w) (hba : b ≠ a) : w.count a < w.length := by
  induction w with
  | nil => simp at hb
  | cons c w ih =>
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · have h1 : (b :: w).count a = w.count a := by
        simp [List.count_cons, hba]
      have h2 : w.count a ≤ w.length := List.count_le_length
      rw [h1]
      simp only [List.length_cons]
      omega
    · have := ih hb
      by_cases hc : c = a
      · have hcount : (c :: w).count a = w.count a + 1 := by
          simp [List.count_cons, hc]
        rw [hcount]
        simp only [List.length_cons]
        omega
      · have hcount : (c :: w).count a = w.count a := by
          simp [List.count_cons, hc]
        rw [hcount]
        simp only [List.length_cons]
        omega

/-- `{w}` 交可分解：有限族严格更小的完备 DFA 语言之交恰为 `{w}`。 -/
def fld_Composite [Nonempty α] [Fintype α] (w : List α) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Type) (_ : ∀ i, Fintype (Q i))
    (D : ∀ i, fld_Dfa α (Q i)),
    (∀ i, Fintype.card (Q i) < fld_minStates w) ∧
    ∀ u, (∀ i, (D i).accepts u) ↔ u = w

/-- 原文周期论证：至多 `n + 1` 状态且接受 `a^n` 的完备 DFA
也接受 `a^{n+kp}`（某周期 `p > 0`，一切 `k`）。 -/
theorem fld_period {Q : Type} [Fintype Q] (D : fld_Dfa α Q) {a : α} {n : ℕ}
    (hcard : Fintype.card Q < n + 2)
    (hacc : D.accepts (List.replicate n a)) :
    ∃ p, 0 < p ∧ ∀ k, D.accepts (List.replicate (n + k * p) a) := by
  set f : Fin (n + 2) → Q :=
    fun i => fld_run D D.start (List.replicate i.val a) with hf
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_fin]; exact hcard)
  wlog hlt : i.val < j.val generalizing i j with H
  · exact H j i (Ne.symm hij) hfeq.symm (by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega)
  refine ⟨j.val - i.val, by omega, fun k => ?_⟩
  have hi : i.val ≤ n := by have := j.isLt; omega
  have hloop : fld_run D (f i) (List.replicate (j.val - i.val) a) = f i := by
    show fld_run D (fld_run D D.start (List.replicate i.val a)) _ = _
    rw [← fld_run_append, ← List.replicate_add]
    have : i.val + (j.val - i.val) = j.val := by omega
    rw [this]
    exact hfeq.symm
  have hrep : fld_run D (f i) (List.replicate (k * (j.val - i.val)) a)
      = f i := by
    induction k with
    | zero => simp only [Nat.zero_mul, List.replicate_zero, fld_run]
    | succ k ih =>
      have h1 : (k + 1) * (j.val - i.val)
          = (j.val - i.val) + k * (j.val - i.val) := by ring
      rw [h1, List.replicate_add, fld_run_append, hloop, ih]
  unfold fld_Dfa.accepts at *
  have h2 : n + k * (j.val - i.val)
      = i.val + (k * (j.val - i.val) + (n - i.val)) := by omega
  rw [h2, List.replicate_add, fld_run_append, List.replicate_add,
    fld_run_append]
  show D.final (fld_run D (fld_run D (f i)
    (List.replicate (k * (j.val - i.val)) a))
    (List.replicate (n - i.val) a)) = true
  rw [hrep]
  show D.final (fld_run D (fld_run D D.start (List.replicate i.val a))
    (List.replicate (n - i.val) a)) = true
  rw [← fld_run_append, ← List.replicate_add]
  have h3 : i.val + (n - i.val) = n := by omega
  rw [h3]
  exact hacc

/-- 主定理（原文全文）：最小状态数 `|w| + 2`；`{w}` 交可分解当且仅当
`w` 使用至少两个不同字母；每个严格更小交分解的每个因子无穷。 -/
theorem fld_main [Nonempty α] [Fintype α] (w : List α) :
    fld_minStates w = w.length + 2 ∧
    (fld_Composite w ↔ ∃ a b, a ∈ w ∧ b ∈ w ∧ a ≠ b) ∧
    (∀ (ι : Type) (_ : Fintype ι) (Q : ι → Type)
      (inst : ∀ i, Fintype (Q i)) (D : ∀ i, fld_Dfa α (Q i)),
      (∀ i, Fintype.card (Q i) < fld_minStates w) →
      (∀ u, (∀ i, (D i).accepts u) ↔ u = w) →
      ∀ i, ¬ (D i).lang.Finite) := by
  have hmin := fld_minStates_eq w
  refine ⟨hmin, ⟨?_, ?_⟩, ?_⟩
  · -- 交可分解 ⟹ 两个不同字母（逆否：`w = a^n` 时周期论证）
    rintro ⟨ι, _, Q, inst, D, hcard, hinter⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨a₀⟩ := ‹Nonempty α›
    -- 取 `w` 中出现的字母（`w` 空时任取）
    obtain ⟨a, ha⟩ : ∃ a, ∀ b ∈ w, b = a := by
      cases w with
      | nil => exact ⟨a₀, by simp⟩
      | cons c w =>
        exact ⟨c, fun b hb => by
          by_contra hbc
          exact hbc (hcon b c hb (by simp))⟩
    have hw : w = List.replicate w.length a :=
      List.eq_replicate_length.mpr ha
    -- 每因子给出周期
    have hper : ∀ i, ∃ p, 0 < p ∧
        ∀ k, (D i).accepts (List.replicate (w.length + k * p) a) := by
      intro i
      apply @fld_period α _ (Q i) (inst i) (D i)
      · rw [hmin] at hcard; exact hcard i
      · have hacc : (D i).accepts w := (hinter w).mpr rfl i
        rwa [hw] at hacc
    choose p hp0 hp using hper
    set L := ∏ i, p i with hL
    have hLpos : 0 < L := Finset.prod_pos (fun i _ => hp0 i)
    have haccL : ∀ i, (D i).accepts (List.replicate (w.length + L) a) := by
      intro i
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
      have : w.length + L = w.length + k * p i := by
        rw [hL, hk, mul_comm]
      rw [this]
      exact hp i k
    have heq := (hinter (List.replicate (w.length + L) a)).mp haccL
    have hlen := congrArg List.length heq
    simp at hlen
    omega
  · -- 两个不同字母 ⟹ 交分解 `B ∩ ⋂_a C_a`
    rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨Option α, inferInstance,
      fun i => match i with
        | none => Fin (w.length + 1)
        | some a => Fin (w.count a + 2),
      fun i => match i with
        | none => inferInstance
        | some _ => inferInstance,
      fun i => match i with
        | none => fld_subseq w
        | some a => fld_count w a,
      ?_, ?_⟩
    · intro i
      rw [hmin]
      cases i with
      | none => simp
      | some a =>
        simp only [Fintype.card_fin]
        have hlt : w.count a < w.length := by
          by_cases hax : a = x
          · subst hax
            exact fld_count_lt_length hy (Ne.symm hxy)
          · exact fld_count_lt_length hx (fun h => hax h.symm)
        omega
    · intro u
      constructor
      · intro hu
        have hcount : ∀ a, u.count a = w.count a := by
          intro a
          exact (fld_count_accepts w a u).mp (hu (some a))
        have hlen : u.length = w.length := by
          rw [← fld_sum_count u, ← fld_sum_count w]
          exact Finset.sum_congr rfl (fun a _ => hcount a)
        have hB := hu none
        unfold fld_Dfa.accepts at hB
        have hrun : fld_run (fld_subseq w) ⟨0, Nat.zero_lt_succ _⟩ u
            = ⟨w.length, Nat.lt_succ_self _⟩ := by
          apply Fin.ext
          have : (fld_subseq w).final
              (fld_run (fld_subseq w) (fld_subseq w).start u) = true := hB
          simpa [fld_subseq] using this
        have := fld_subseq_eq_of_run w u 0 (by simp [hlen]) hrun
        simpa using this
      · intro hu
        subst hu
        intro i
        cases i with
        | none =>
          unfold fld_Dfa.accepts
          have hrun := fld_subseq_run_drop u u.length 0 (by simp)
          have hrun' : fld_run (fld_subseq u) (fld_subseq u).start u
              = ⟨u.length, Nat.lt_succ_self _⟩ := by
            simpa [fld_subseq] using hrun
          rw [hrun']
          simp [fld_subseq]
        | some a => exact (fld_count_accepts u a u).mpr rfl
  · -- 每因子无穷
    intro ι _ Q inst D hcard hinter i
    apply @fld_factor_infinite α _ _ (Q i) (inst i) (D i)
    · rw [hmin] at hcard; exact hcard i
    · exact (hinter w).mpr rfl i

end Fld
