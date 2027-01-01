import TranslucentSim
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# 有界模拟器：段内重复判死与步数界（原文 §1 计数部分）

原文 `LinearWordRAMMembership.md` §1：删除至多 `n` 次；无删除段内段首状态
重复即整段周期循环、永不接受，故每段至多 `|Q| + 1` 次端标记步，
总查询/删除/状态更新 `O(n)`（机器固定）。

本文件在 `TranslucentSim.lean` 的模拟步 `ta_sim` 上加段首配置记录集 `seen`：
端标记步落回开头时若配置已在 `seen` 中则判拒绝（死循环），否则记入；
删除步清空 `seen`。势函数 `card s * (|Q|+1) + (|Q| - card seen) + 1`
每步严格下降，故步数 `≤ n * (|Q|+1) + |Q| + 1`，且接受性与模拟器一致。
-/

namespace Ta

variable {A Q : Type*} [Fintype Q] [DecidableEq Q]
variable (M : Ta_Machine A Q) {n : ℕ} (w : Fin n → A)

/-- 配置的可判定相等（`seen` 集需要）。 -/
instance : DecidableEq (Ta_Cfg Q n)
  | .halt b, .halt b' => decidable_of_iff (b = b') (by simp)
  | .run q s h, .run q' s' h' =>
    decidable_of_iff (q = q' ∧ s = s' ∧ h = h') (by simp [Ta_Cfg.run.injEq])
  | .halt _, .run _ _ _ => isFalse (by simp)
  | .run _ _ _, .halt _ => isFalse (by simp)

/-- 有界模拟配置：模拟配置 + 本段已见段首配置集。 -/
structure Ta_BCfg (Q : Type*) (n : ℕ) where
  cfg : Ta_Cfg Q n
  seen : Finset (Ta_Cfg Q n)
deriving DecidableEq

/-- 初始有界配置：段首即初始配置时先记入。 -/
def ta_binit (c : Ta_Cfg Q n) : Ta_BCfg Q n :=
  ⟨c, match c with | .run _ _ 0 => {c} | _ => ∅⟩

/-- 有界模拟一步：走 `ta_sim`；无删除落回段首且配置重复则判拒绝，
无删除新段首记入 `seen`，删除则清空 `seen`。 -/
def ta_bstep (b : Ta_BCfg Q n) : Ta_BCfg Q n :=
  match b.cfg with
  | .halt _ => b
  | .run _ s _ =>
    match ta_sim M w b.cfg with
    | .halt b' => ⟨.halt b', b.seen⟩
    | .run q' s' h' =>
      if s' = s then
        if Ta_Cfg.run q' s' h' ∈ b.seen then ⟨.halt false, b.seen⟩
        else ⟨.run q' s' h', insert (Ta_Cfg.run q' s' h') b.seen⟩
      else ⟨.run q' s' h', ∅⟩

/-- 有界步在停机配置上不动。 -/
theorem ta_bstep_halt {b : Ta_BCfg Q n} {b' : Bool} (h : b.cfg = .halt b') :
    ta_bstep M w b = b := by
  unfold ta_bstep; rw [h]

/-- 有界步在运行配置上的展开。 -/
theorem ta_bstep_run {b : Ta_BCfg Q n} {q : Q} {s : Finset (Fin n)} {h : ℕ}
    (hcfg : b.cfg = .run q s h) :
    ta_bstep M w b =
      match ta_sim M w (Ta_Cfg.run q s h) with
      | .halt b' => ⟨.halt b', b.seen⟩
      | .run q' s' h' =>
        if s' = s then
          if Ta_Cfg.run q' s' h' ∈ b.seen then ⟨.halt false, b.seen⟩
          else ⟨.run q' s' h', insert (Ta_Cfg.run q' s' h') b.seen⟩
        else ⟨.run q' s' h', ∅⟩ := by
  unfold ta_bstep; rw [hcfg]

/-- 势函数：删除使 `card s` 降，段内端步使 `card seen` 升。 -/
def ta_bpot (b : Ta_BCfg Q n) : ℕ :=
  match b.cfg with
  | .halt _ => 0
  | .run _ s _ => s.card * (Fintype.card Q + 1) + (Fintype.card Q - b.seen.card) + 1

/-- `seen` 不变量：元素都是当前段的段首配置（同一 `s`、磁头在开头）。 -/
def ta_binv (b : Ta_BCfg Q n) : Prop :=
  match b.cfg with
  | .halt _ => True
  | .run _ s _ => ∀ c ∈ b.seen, ∃ q, c = .run q s 0

theorem ta_binv_init (c : Ta_Cfg Q n) : ta_binv (ta_binit c) := by
  unfold ta_binit ta_binv
  cases c with
  | halt b => trivial
  | run q s h =>
    cases h with
    | zero => intro c hc; simp at hc; exact ⟨q, hc⟩
    | succ h => intro c hc; simp at hc

/-- 模拟步的剩余集只减不增，且不变时必是端标记落回开头。 -/
theorem ta_sim_run_cases {q : Q} {s : Finset (Fin n)} {h : ℕ}
    {q' : Q} {s' : Finset (Fin n)} {h' : ℕ}
    (hc : ta_sim M w (.run q s h) = .run q' s' h') :
    s' ⊆ s ∧ (s' = s → h' = 0) ∧ (s' ≠ s → s'.card < s.card) := by
  cases hq : ta_query M w q s h with
  | none =>
    have hsim : ta_sim M w (Ta_Cfg.run q s h) = ta_end M q s := by
      simp [ta_sim, hq]
    rw [hsim] at hc
    unfold ta_end at hc
    cases hδe : M.δe q with
    | none => rw [hδe] at hc; cases hc
    | some e =>
      cases e with
      | inl b => rw [hδe] at hc; cases hc
      | inr q'' =>
        rw [hδe] at hc
        cases hc
        exact ⟨Finset.Subset.rfl, fun _ => rfl, fun hne => absurd rfl hne⟩
  | some x =>
    have hx : x ∈ s := ((ta_query_eq_some_iff M w).mp hq).1
    have hsim : ta_sim M w (Ta_Cfg.run q s h) = ta_read M w q s x := by
      simp [ta_sim, hq]
    rw [hsim] at hc
    unfold ta_read at hc
    cases hδ : M.δ q (w x) with
    | none => rw [hδ] at hc; cases hc
    | some q'' =>
      rw [hδ] at hc
      cases hc
      refine ⟨Finset.erase_subset x s, fun he => ?_,
        fun _ => Finset.card_erase_lt_of_mem hx⟩
      have hnot : x ∉ s.erase x := fun hh => (Finset.mem_erase.mp hh).1 rfl
      rw [he] at hnot
      exact absurd hx hnot

theorem ta_binv_step {b : Ta_BCfg Q n} (hb : ta_binv b) :
    ta_binv (ta_bstep M w b) := by
  cases hcfg : b.cfg with
  | halt b' =>
    have : ta_bstep M w b = b := by unfold ta_bstep; rw [hcfg]
    rw [this]; exact hb
  | run q s h =>
    have hb' : ∀ c ∈ b.seen, ∃ q', c = .run q' s 0 := by
      unfold ta_binv at hb; rw [hcfg] at hb; exact hb
    have hbstep : ta_bstep M w b =
        match ta_sim M w (Ta_Cfg.run q s h) with
        | .halt b' => ⟨.halt b', b.seen⟩
        | .run q' s' h' =>
          if s' = s then
            if Ta_Cfg.run q' s' h' ∈ b.seen then ⟨.halt false, b.seen⟩
            else ⟨.run q' s' h', insert (Ta_Cfg.run q' s' h') b.seen⟩
          else ⟨.run q' s' h', ∅⟩ := by
      unfold ta_bstep; rw [hcfg]
    rw [hbstep]
    cases hsim : ta_sim M w (Ta_Cfg.run q s h) with
    | halt b' => trivial
    | run q' s' h' =>
      dsimp only
      by_cases hs : s' = s
      · rw [if_pos hs]
        by_cases hmem : Ta_Cfg.run q' s' h' ∈ b.seen
        · rw [if_pos hmem]; trivial
        · rw [if_neg hmem]
          intro c hc
          rw [Finset.mem_insert] at hc
          have h0 : h' = 0 := (ta_sim_run_cases M w hsim).2.1 hs
          cases hc with
          | inl hc => exact ⟨q', by rw [hc, h0]⟩
          | inr hc =>
            obtain ⟨q'', hq''⟩ := hb' c hc
            exact ⟨q'', by rw [hq'', hs]⟩
      · rw [if_neg hs]
        intro c hc; simp at hc

/-- `seen` 大小不超过 `|Q|`（段首配置由状态决定）。 -/
theorem ta_seen_card_le {b : Ta_BCfg Q n} (hb : ta_binv b)
    {q : Q} {s : Finset (Fin n)} {h : ℕ} (hcfg : b.cfg = .run q s h) :
    b.seen.card ≤ Fintype.card Q := by
  have hsub : b.seen ⊆ Finset.image (fun q' => Ta_Cfg.run q' s 0) Finset.univ := by
    intro c hc
    have hb' : ∀ c ∈ b.seen, ∃ q', c = .run q' s 0 := by
      unfold ta_binv at hb; rw [hcfg] at hb; exact hb
    obtain ⟨q', rfl⟩ := hb' c hc
    exact Finset.mem_image.mpr ⟨q', Finset.mem_univ q', rfl⟩
  calc b.seen.card ≤ (Finset.image (fun q' => Ta_Cfg.run q' s 0) Finset.univ).card :=
        Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card Q := Finset.card_univ

/-- 势函数每步严格下降（运行配置上）。 -/
theorem ta_bpot_step_lt {b : Ta_BCfg Q n} (hb : ta_binv b)
    {q : Q} {s : Finset (Fin n)} {h : ℕ} (hcfg : b.cfg = .run q s h) :
    ta_bpot (ta_bstep M w b) < ta_bpot b := by
  have hseen := ta_seen_card_le hb hcfg
  have hbstep : ta_bstep M w b =
      match ta_sim M w (Ta_Cfg.run q s h) with
      | .halt b' => ⟨.halt b', b.seen⟩
      | .run q' s' h' =>
        if s' = s then
          if Ta_Cfg.run q' s' h' ∈ b.seen then ⟨.halt false, b.seen⟩
          else ⟨.run q' s' h', insert (Ta_Cfg.run q' s' h') b.seen⟩
        else ⟨.run q' s' h', ∅⟩ := by
    unfold ta_bstep; rw [hcfg]
  rw [hbstep]
  unfold ta_bpot
  rw [hcfg]
  cases hsim : ta_sim M w (Ta_Cfg.run q s h) with
  | halt b' => simp
  | run q' s' h' =>
    simp only [ta_bpot]
    obtain ⟨-, -, hcard⟩ := ta_sim_run_cases M w hsim
    by_cases hs : s' = s
    · rw [if_pos hs]
      by_cases hmem : Ta_Cfg.run q' s' h' ∈ b.seen
      · rw [if_pos hmem]; simp
      · have hseen' : b.seen.card + 1 ≤ Fintype.card Q := by
          have h := ta_seen_card_le (ta_binv_step M w hb)
            (b := ta_bstep M w b) (q := q') (s := s') (h := h') (by
              rw [hbstep, hsim]; dsimp only; rw [if_pos hs, if_neg hmem])
          rw [hbstep, hsim] at h
          dsimp only at h
          rw [if_pos hs, if_neg hmem, Finset.card_insert_of_notMem hmem] at h
          exact h
        rw [if_neg hmem, Finset.card_insert_of_notMem hmem, hs]
        show s.card * (Fintype.card Q + 1) +
              (Fintype.card Q - (b.seen.card + 1)) + 1 <
            s.card * (Fintype.card Q + 1) + (Fintype.card Q - b.seen.card) + 1
        have hlt : Fintype.card Q - (b.seen.card + 1) + 1 ≤
            Fintype.card Q - b.seen.card := by omega
        omega
    · rw [if_neg hs]
      have hlt := hcard hs
      simp only [Finset.card_empty]
      have h1 : (s'.card + 1) * (Fintype.card Q + 1) ≤
          s.card * (Fintype.card Q + 1) :=
        Nat.mul_le_mul_right _ hlt
      have hexp : (s'.card + 1) * (Fintype.card Q + 1) =
          s'.card * (Fintype.card Q + 1) + (Fintype.card Q + 1) := by ring
      omega

/-- 有界模拟必在势函数步数内停机。 -/
theorem ta_bstep_halts (b : Ta_BCfg Q n) (hb : ta_binv b) :
    ∃ k ≤ ta_bpot b, ∃ b', ((ta_bstep M w)^[k] b).cfg = .halt b' := by
  induction hpot : ta_bpot b using Nat.strong_induction_on generalizing b with
  | _ p ih =>
    cases hcfg : b.cfg with
    | halt b' => exact ⟨0, by simp [ta_bpot, hcfg], b', hcfg⟩
    | run q s h =>
      obtain ⟨k, hk, b', hb'⟩ := ih (ta_bpot (ta_bstep M w b))
        (by rw [← hpot]; exact ta_bpot_step_lt M w hb hcfg) (ta_bstep M w b)
        (ta_binv_step M w hb) rfl
      refine ⟨k + 1, ?_, b', ?_⟩
      · have := ta_bpot_step_lt M w hb hcfg; omega
      · rw [Function.iterate_succ_apply]; exact hb'

/-- 初始势函数界：步数 `≤ n * (|Q|+1) + |Q| + 1`。 -/
theorem ta_bpot_init_le (c : Ta_Cfg Q n) :
    ta_bpot (ta_binit c) ≤ n * (Fintype.card Q + 1) + Fintype.card Q + 1 := by
  unfold ta_binit ta_bpot
  cases c with
  | halt b => simp
  | run q s h =>
    have hs : s.card ≤ n := by
      calc s.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ s)
        _ = n := by simp
    cases h with
    | zero =>
      simp only [Finset.card_singleton]
      have := Nat.mul_le_mul_right (Fintype.card Q + 1) hs
      omega
    | succ h =>
      simp only [Finset.card_empty, Nat.sub_zero]
      have := Nat.mul_le_mul_right (Fintype.card Q + 1) hs
      omega

/-! ## 接受等价：判死只发生在真死循环时 -/

/-- 停机配置在模拟器迭代下不动。 -/
theorem ta_sim_iterate_halt (b : Bool) (k : ℕ) :
    (ta_sim M w)^[k] (.halt b : Ta_Cfg Q n) = .halt b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, ta_sim_halt]

/-- 重复运行配置 ⟹ 永不接受（周期轨道）。 -/
theorem ta_no_accept_of_repeat {c : Ta_Cfg Q n} {i j : ℕ} (hij : i < j)
    {q : Q} {s : Finset (Fin n)}
    (hi : (ta_sim M w)^[i] c = .run q s 0) (hj : (ta_sim M w)^[j] c = .run q s 0) :
    ¬ ta_accepts_sim M w c := by
  rintro ⟨k, hk⟩
  have hrep : (ta_sim M w)^[i] c = (ta_sim M w)^[j] c := by rw [hi, hj]
  obtain ⟨r, hrj, hrr⟩ := ta_orbit_periodic hij hrep k
  rw [hk] at hrr
  -- hrr : halt true = sim^[r] c；r ≤ i 或 i ≤ r 均推出段首配置为 halt，矛盾
  by_cases hri : r ≤ i
  · have : (ta_sim M w)^[i] c = .halt true := by
      conv_lhs => rw [show i = (i - r) + r by omega]
      rw [Function.iterate_add_apply, ← hrr, ta_sim_iterate_halt M w]
    rw [hi] at this; cases this
  · have : (ta_sim M w)^[j] c = .halt true := by
      conv_lhs => rw [show j = (j - r) + r by omega]
      rw [Function.iterate_add_apply, ← hrr, ta_sim_iterate_halt M w]
    rw [hj] at this; cases this

/-- 跟踪不变量：有界模拟要么与模拟器同步（且 `seen` 都是过去的段首配置），
要么已判死（此时模拟器或已拒绝、或出现段首重复）。 -/
theorem ta_btrack (c : Ta_Cfg Q n) (t : ℕ) :
    (((ta_bstep M w)^[t] (ta_binit c)).cfg = (ta_sim M w)^[t] c ∧
      ∀ c' ∈ ((ta_bstep M w)^[t] (ta_binit c)).seen,
        ∃ i ≤ t, (ta_sim M w)^[i] c = c') ∨
    (((ta_bstep M w)^[t] (ta_binit c)).cfg = .halt false ∧
      ((ta_sim M w)^[t] c = .halt false ∨
        ∃ i j, i < j ∧ j ≤ t ∧ ∃ q s, (ta_sim M w)^[i] c = .run q s 0 ∧
          (ta_sim M w)^[j] c = .run q s 0)) := by
  induction t with
  | zero =>
    left
    refine ⟨rfl, ?_⟩
    unfold ta_binit
    cases c with
    | halt b => intro c' hc; simp at hc
    | run q s h =>
      cases h with
      | zero =>
        intro c' hc; simp at hc; exact ⟨0, le_rfl, by rw [hc]; rfl⟩
      | succ h => intro c' hc; simp at hc
  | succ t ih =>
    cases ih with
    | inr hdead =>
      right
      obtain ⟨hcfg, hwhy⟩ := hdead
      constructor
      · rw [Function.iterate_succ_apply', ta_bstep_halt M w hcfg, hcfg]
      · cases hwhy with
        | inl hrej =>
          left
          rw [Function.iterate_succ_apply', hrej, ta_sim_halt]
        | inr hrep =>
          right
          obtain ⟨i, j, hij, hj, q, s, hi, hj'⟩ := hrep
          exact ⟨i, j, hij, by omega, q, s, hi, hj'⟩
    | inl hsync =>
      obtain ⟨hcfg, hseen⟩ := hsync
      set b := (ta_bstep M w)^[t] (ta_binit c) with hb
      cases hbcfg : b.cfg with
      | halt b' =>
        left
        constructor
        · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hcfg, hbcfg,
            ta_sim_halt]
          rw [ta_bstep_halt M w hbcfg, hbcfg]
        · intro c' hc
          have : ((ta_bstep M w)^[t + 1] (ta_binit c)).seen = b.seen := by
            rw [Function.iterate_succ_apply', ta_bstep_halt M w hbcfg]
          rw [this] at hc
          obtain ⟨i, hi, hci⟩ := hseen c' hc
          exact ⟨i, by omega, hci⟩
      | run q s h =>
        have hsimcfg : (ta_sim M w)^[t] c = .run q s h := by rw [← hcfg, hbcfg]
        cases hsim : ta_sim M w (Ta_Cfg.run q s h) with
        | halt b' =>
          left
          constructor
          · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsimcfg, hsim]
            rw [ta_bstep_run M w hbcfg, hsim]
          · intro c' hc
            have : ((ta_bstep M w)^[t + 1] (ta_binit c)).seen = b.seen := by
              rw [Function.iterate_succ_apply']
              rw [ta_bstep_run M w hbcfg, hsim]
            rw [this] at hc
            obtain ⟨i, hi, hci⟩ := hseen c' hc
            exact ⟨i, by omega, hci⟩
        | run q' s' h' =>
          by_cases hs : s' = s
          · by_cases hmem : Ta_Cfg.run q' s' h' ∈ b.seen
            · -- 判死：段首重复
              right
              have h0 : h' = 0 := (ta_sim_run_cases M w hsim).2.1 hs
              obtain ⟨i, hi, hci⟩ := hseen _ hmem
              constructor
              · rw [Function.iterate_succ_apply']
                rw [ta_bstep_run M w hbcfg, hsim]; dsimp only; rw [if_pos hs, if_pos hmem]
              · right
                refine ⟨i, t + 1, by omega, le_rfl, q', s, ?_, ?_⟩
                · rw [hci, hs, h0]
                · rw [Function.iterate_succ_apply', hsimcfg, hsim, hs, h0]
            · left
              constructor
              · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsimcfg, hsim]
                rw [ta_bstep_run M w hbcfg, hsim]; dsimp only; rw [if_pos hs, if_neg hmem]
              · intro c' hc
                have hseen' : ((ta_bstep M w)^[t + 1] (ta_binit c)).seen
                    = insert (Ta_Cfg.run q' s' h') b.seen := by
                  rw [Function.iterate_succ_apply']
                  rw [ta_bstep_run M w hbcfg, hsim]; dsimp only; rw [if_pos hs, if_neg hmem]
                rw [hseen', Finset.mem_insert] at hc
                cases hc with
                | inl hc =>
                  exact ⟨t + 1, le_rfl, by
                    rw [Function.iterate_succ_apply', hsimcfg, hsim, hc]⟩
                | inr hc =>
                  obtain ⟨i, hi, hci⟩ := hseen c' hc
                  exact ⟨i, by omega, hci⟩
          · left
            constructor
            · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsimcfg, hsim]
              rw [ta_bstep_run M w hbcfg, hsim]; dsimp only; rw [if_neg hs]
            · intro c' hc
              have hseen' : ((ta_bstep M w)^[t + 1] (ta_binit c)).seen = ∅ := by
                rw [Function.iterate_succ_apply']
                rw [ta_bstep_run M w hbcfg, hsim]; dsimp only; rw [if_neg hs]
              rw [hseen'] at hc; simp at hc

/-- 有界模拟接受 ⟺ 模拟器接受。 -/
theorem ta_baccepts_iff (c : Ta_Cfg Q n) :
    (∃ k, ((ta_bstep M w)^[k] (ta_binit c)).cfg = .halt true) ↔
      ta_accepts_sim M w c := by
  constructor
  · rintro ⟨k, hk⟩
    cases ta_btrack M w c k with
    | inl hsync => exact ⟨k, by rw [← hsync.1, hk]⟩
    | inr hdead => rw [hdead.1] at hk; cases hk
  · rintro ⟨k, hk⟩
    cases ta_btrack M w c k with
    | inl hsync => exact ⟨k, by rw [hsync.1, hk]⟩
    | inr hdead =>
      exfalso
      cases hdead.2 with
      | inl hrej => rw [hk] at hrej; cases hrej
      | inr hrep =>
        obtain ⟨i, j, hij, -, q, s, hi, hj⟩ := hrep
        exact ta_no_accept_of_repeat M w hij hi hj ⟨k, hk⟩

/-- 主定理（§1 计数）：有界模拟在 `n * (|Q|+1) + |Q| + 1` 步内停机，
接受 ⟺ 语义接受（合法配置）。 -/
theorem ta_bounded_main {c : Ta_Cfg Q n} (hc : ta_ok c) :
    (∃ k ≤ n * (Fintype.card Q + 1) + Fintype.card Q + 1,
      ∃ b', ((ta_bstep M w)^[k] (ta_binit c)).cfg = .halt b') ∧
    ((∃ k, ((ta_bstep M w)^[k] (ta_binit c)).cfg = .halt true) ↔
      ta_accepts_sem M w c) := by
  refine ⟨?_, (ta_baccepts_iff M w c).trans (ta_accepts_iff M w hc)⟩
  obtain ⟨k, hk, b', hb'⟩ := ta_bstep_halts M w (ta_binit c) (ta_binv_init c)
  exact ⟨k, le_trans hk (ta_bpot_init_le c), b', hb'⟩

end Ta
