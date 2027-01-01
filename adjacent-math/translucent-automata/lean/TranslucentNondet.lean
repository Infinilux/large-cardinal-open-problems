import TranslucentBound
import Mathlib.Tactic.Ring

/-!
# 非确定推广（原文 §4 末段）

原文：非确定版同样有 `O(n log n)` log-cost 界——接受分支上无删除段内的
重复配置可删去，故至多 `O(n)` 个显著动作需考虑，同一数据结构实现每条
有界分支。

形式化：非确定机器 `Ta_NMachine`（转移为有限集值），小步关系 `ta_nrel`
（查后继读字母 / 端标记，各选一转移；无转移则该分支拒绝）。
主定理 `ta_nondet_bounded`：接受 ⟹ 存在长度
`≤ n * (|Q|+1) + |Q| + 1` 的接受路径。证明按原文：取最短接受路径，
段首配置在其中不重复（否则删去中间段更短），故可沿路径维护段首记录集
`seen` 且势函数每步下降，长度被初始势界住。
-/

namespace Ta

variable {A Q : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
variable {n : ℕ}

/-- 非确定 nrDFAwtl：转移为有限集值。 -/
structure Ta_NMachine (A Q : Type*) where
  τ : Q → A → Bool
  δ : Q → A → Finset Q
  δe : Q → Finset (Bool ⊕ Q)

variable (NM : Ta_NMachine A Q) (w : Fin n → A)

/-- 借确定性机器外壳复用后继查询 `ta_query`（只用 `τ`）。 -/
def ta_nshell : Ta_Machine A Q := ⟨NM.τ, fun _ _ => none, fun _ => none⟩

/-- 非确定小步关系。 -/
inductive ta_nrel (NM : Ta_NMachine A Q) (w : Fin n → A) : Ta_Cfg Q n → Ta_Cfg Q n → Prop where
  | halt (b : Bool) : ta_nrel NM w (.halt b) (.halt b)
  | read {q : Q} {s : Finset (Fin n)} {h : ℕ} {x : Fin n} {q' : Q}
      (hx : ta_query (ta_nshell NM) w q s h = some x)
      (hq' : q' ∈ NM.δ q (w x)) :
      ta_nrel NM w (.run q s h) (.run q' (s.erase x) (x.val + 1))
  | read_reject {q : Q} {s : Finset (Fin n)} {h : ℕ} {x : Fin n}
      (hx : ta_query (ta_nshell NM) w q s h = some x)
      (hδ : NM.δ q (w x) = ∅) :
      ta_nrel NM w (.run q s h) (.halt false)
  | end_halt {q : Q} {s : Finset (Fin n)} {h : ℕ} {b : Bool}
      (hx : ta_query (ta_nshell NM) w q s h = none)
      (hb : Sum.inl b ∈ NM.δe q) :
      ta_nrel NM w (.run q s h) (.halt b)
  | end_cont {q : Q} {s : Finset (Fin n)} {h : ℕ} {q' : Q}
      (hx : ta_query (ta_nshell NM) w q s h = none)
      (hq' : Sum.inr q' ∈ NM.δe q) :
      ta_nrel NM w (.run q s h) (.run q' s 0)
  | end_reject {q : Q} {s : Finset (Fin n)} {h : ℕ}
      (hx : ta_query (ta_nshell NM) w q s h = none)
      (hδ : NM.δe q = ∅) :
      ta_nrel NM w (.run q s h) (.halt false)

/-- 长度为 `k` 的路径。 -/
inductive ta_npath (NM : Ta_NMachine A Q) (w : Fin n → A) : ℕ → Ta_Cfg Q n → Ta_Cfg Q n → Prop where
  | zero (c : Ta_Cfg Q n) : ta_npath NM w 0 c c
  | succ {k : ℕ} {c e d : Ta_Cfg Q n} :
      ta_nrel NM w c e → ta_npath NM w k e d → ta_npath NM w (k + 1) c d

theorem ta_npath_trans {i j : ℕ} {c e d : Ta_Cfg Q n}
    (h1 : ta_npath NM w i c e) (h2 : ta_npath NM w j e d) :
    ta_npath NM w (i + j) c d := by
  induction h1 with
  | zero => simpa using h2
  | succ hrel _ ih =>
    rw [Nat.add_right_comm]
    exact ta_npath.succ hrel (ih h2)

/-- 非确定接受：存在接受路径。 -/
def ta_naccepts (c : Ta_Cfg Q n) : Prop :=
  ∃ k, ta_npath NM w k c (.halt true)

/-- 小步的剩余集性质（与确定性版相同）。 -/
theorem ta_nrel_run_cases {q : Q} {s : Finset (Fin n)} {h : ℕ}
    {q' : Q} {s' : Finset (Fin n)} {h' : ℕ}
    (hc : ta_nrel NM w (.run q s h) (.run q' s' h')) :
    s' ⊆ s ∧ (s' = s → h' = 0) ∧ (s' ≠ s → s'.card < s.card) := by
  cases hc with
  | read hx hq' =>
    have hxmem := ((ta_query_eq_some_iff (ta_nshell NM) w).mp hx).1
    refine ⟨Finset.erase_subset _ s, fun he => ?_, fun _ => Finset.card_erase_lt_of_mem hxmem⟩
    have hlt := Finset.card_erase_lt_of_mem hxmem
    rw [he] at hlt
    exact absurd hlt (lt_irrefl _)
  | end_cont hx hq' =>
    exact ⟨Finset.Subset.rfl, fun _ => rfl, fun hne => absurd rfl hne⟩

/-! ## 带段首记录的路径：势函数每步下降 -/

/-- 有界非确定步：非确定步 + `seen` 更新（重复段首不许走，删除清空）。 -/
def ta_nbrel (b b' : Ta_BCfg Q n) : Prop :=
  (∃ q s h, b.cfg = .run q s h) ∧ ta_nrel NM w b.cfg b'.cfg ∧
    match b.cfg, b'.cfg with
    | .run _ s _, .run _ s' _ =>
      if s' = s then b'.cfg ∉ b.seen ∧ b'.seen = insert b'.cfg b.seen
      else b'.seen = ∅
    | _, _ => b'.seen = b.seen

/-- 有界路径。 -/
inductive ta_nbpath (NM : Ta_NMachine A Q) (w : Fin n → A) : ℕ → Ta_BCfg Q n → Ta_BCfg Q n → Prop where
  | zero (b : Ta_BCfg Q n) : ta_nbpath NM w 0 b b
  | succ {k : ℕ} {b e d : Ta_BCfg Q n} :
      ta_nbrel NM w b e → ta_nbpath NM w k e d → ta_nbpath NM w (k + 1) b d

/-- 有界步使势函数严格下降。 -/
theorem ta_nbrel_pot_lt {b b' : Ta_BCfg Q n} (hb : ta_binv b)
    (hstep : ta_nbrel NM w b b') : ta_bpot b' < ta_bpot b := by
  obtain ⟨⟨q, s, h, hcfg⟩, hrel, hseen⟩ := hstep
  have hseen_card := ta_seen_card_le hb hcfg
  cases hcfg' : b'.cfg with
  | halt b'' =>
    unfold ta_bpot
    rw [hcfg, hcfg']
    simp
  | run q' s' h' =>
    rw [hcfg, hcfg'] at hrel
    have hseen : (if s' = s then Ta_Cfg.run q' s' h' ∉ b.seen ∧
        b'.seen = insert (Ta_Cfg.run q' s' h') b.seen else b'.seen = ∅) := by
      rw [hcfg, hcfg'] at hseen; exact hseen
    obtain ⟨-, -, hcard⟩ := ta_nrel_run_cases NM w hrel
    unfold ta_bpot
    rw [hcfg, hcfg']
    by_cases hs : s' = s
    · rw [if_pos hs] at hseen
      have h0 : h' = 0 := (ta_nrel_run_cases NM w hrel).2.1 hs
      have hcard' : b.seen.card + 1 ≤ Fintype.card Q := by
        have hsub : insert (Ta_Cfg.run q' s' h') b.seen ⊆
            Finset.image (fun q'' => Ta_Cfg.run q'' s 0) (Finset.univ : Finset Q) := by
          intro c hc
          rw [Finset.mem_insert] at hc
          cases hc with
          | inl hc =>
            rw [hc, hs, h0]
            exact Finset.mem_image.mpr ⟨q', Finset.mem_univ q', rfl⟩
          | inr hc =>
            have hb' : ∀ c ∈ b.seen, ∃ q'', c = .run q'' s 0 := by
              unfold ta_binv at hb; rw [hcfg] at hb; exact hb
            obtain ⟨q'', rfl⟩ := hb' c hc
            exact Finset.mem_image.mpr ⟨q'', Finset.mem_univ q'', rfl⟩
        have h1 := Finset.card_le_card hsub
        have h2 : (Finset.image (fun q'' => Ta_Cfg.run q'' s 0)
            (Finset.univ : Finset Q)).card ≤ Fintype.card Q := by
          calc (Finset.image (fun q'' => Ta_Cfg.run q'' s 0) (Finset.univ : Finset Q)).card
              ≤ (Finset.univ : Finset Q).card := Finset.card_image_le
            _ = Fintype.card Q := Finset.card_univ
        rw [Finset.card_insert_of_notMem hseen.1] at h1
        omega
      rw [hseen.2, Finset.card_insert_of_notMem hseen.1, hs]
      show s.card * (Fintype.card Q + 1) +
            (Fintype.card Q - (b.seen.card + 1)) + 1 <
          s.card * (Fintype.card Q + 1) + (Fintype.card Q - b.seen.card) + 1
      omega
    · rw [if_neg hs] at hseen
      rw [hseen]
      simp only [Finset.card_empty]
      have hlt := hcard hs
      have h1 : (s'.card + 1) * (Fintype.card Q + 1) ≤ s.card * (Fintype.card Q + 1) :=
        Nat.mul_le_mul_right _ hlt
      have hexp : (s'.card + 1) * (Fintype.card Q + 1) =
          s'.card * (Fintype.card Q + 1) + (Fintype.card Q + 1) := by ring
      show s'.card * (Fintype.card Q + 1) + (Fintype.card Q - 0) + 1 <
          s.card * (Fintype.card Q + 1) + (Fintype.card Q - b.seen.card) + 1
      omega

/-- 有界步保持 `seen` 不变量。 -/
theorem ta_nbrel_binv {b b' : Ta_BCfg Q n} (hb : ta_binv b)
    (hstep : ta_nbrel NM w b b') : ta_binv b' := by
  obtain ⟨⟨q, s, h, hcfg⟩, hrel, hseen⟩ := hstep
  unfold ta_binv at *
  cases hcfg' : b'.cfg with
  | halt b'' => trivial
  | run q' s' h' =>
    rw [hcfg, hcfg'] at hrel
    have hseen : (if s' = s then Ta_Cfg.run q' s' h' ∉ b.seen ∧
        b'.seen = insert (Ta_Cfg.run q' s' h') b.seen else b'.seen = ∅) := by
      rw [hcfg, hcfg'] at hseen; exact hseen
    by_cases hs : s' = s
    · rw [if_pos hs] at hseen
      intro c hc
      rw [hseen.2, Finset.mem_insert] at hc
      cases hc with
      | inl hc =>
        exact ⟨q', by rw [hc, hs, (ta_nrel_run_cases NM w hrel).2.1 hs]⟩
      | inr hc =>
        rw [hcfg] at hb
        obtain ⟨q'', hq''⟩ := hb c hc
        exact ⟨q'', by rw [hq'', hs]⟩
    · rw [if_neg hs] at hseen
      intro c hc
      rw [hseen] at hc
      simp at hc

/-- 有界路径长度被初始势界住。 -/
theorem ta_nbpath_length_le {k : ℕ} {b b' : Ta_BCfg Q n}
    (hb : ta_binv b) (hpath : ta_nbpath NM w k b b') :
    k + ta_bpot b' ≤ ta_bpot b := by
  induction hpath with
  | zero => simp
  | succ hstep _ ih =>
    have hlt := ta_nbrel_pot_lt NM w hb hstep
    have := ih (ta_nbrel_binv NM w hb hstep)
    omega


/-- 从停机配置出发的路径只能停在原地。 -/
theorem ta_npath_halt {k : ℕ} {b : Bool} {d : Ta_Cfg Q n}
    (hpath : ta_npath NM w k (.halt b) d) : d = .halt b := by
  induction k generalizing d with
  | zero => cases hpath; rfl
  | succ k ih =>
    cases hpath with
    | succ hrel hrest =>
      cases hrel with
      | halt b' => exact ih hrest

/-- `c'` 在长度 `k` 的接受路径中于第 `i ≥ 1` 步出现。 -/
def ta_occurs (k : ℕ) (c c' : Ta_Cfg Q n) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ k ∧ ta_npath NM w i c c' ∧ ta_npath NM w (k - i) c' (.halt true)

/-- 最短接受路径可沿途维护段首记录：段首配置不重复出现
（重复则删去中间段得到更短接受路径，与最短矛盾，原文的论证）。 -/
theorem ta_nbpath_of_minimal {k : ℕ} {c : Ta_Cfg Q n}
    (hpath : ta_npath NM w k c (.halt true))
    (hmin : ∀ j < k, ¬ ta_npath NM w j c (.halt true))
    {seen : Finset (Ta_Cfg Q n)} (hbinv : ta_binv (⟨c, seen⟩ : Ta_BCfg Q n))
    (hseen : ∀ c' ∈ seen, ¬ ta_occurs NM w k c c') :
    ∃ b', ta_nbpath NM w k (⟨c, seen⟩ : Ta_BCfg Q n) b' ∧ b'.cfg = .halt true := by
  induction k generalizing c seen with
  | zero =>
    cases hpath
    exact ⟨⟨.halt true, seen⟩, ta_nbpath.zero _, rfl⟩
  | succ k ih =>
    cases hpath with
    | succ hrel hrest =>
      rename_i e
      -- c 必为运行配置：停机则一步到停机、与最短矛盾或到不了接受
      obtain ⟨q, s, h, rfl⟩ : ∃ q s h, c = .run q s h := by
        cases c with
        | run q s h => exact ⟨q, s, h, rfl⟩
        | halt b =>
          cases hrel with
          | halt b' =>
            have hb : b = true := by
              have := ta_npath_halt NM w hrest
              cases this; rfl
            subst hb
            exact absurd (ta_npath.zero (.halt true)) (hmin 0 (by omega))
      cases he : e with
      | halt b'' =>
        rw [he] at hrel hrest
        have hb : b'' = true := by
          have := ta_npath_halt NM w hrest
          cases this; rfl
        subst hb
        have hk : k = 0 := by
          by_contra hk
          exact hmin 1 (by omega) (ta_npath.succ hrel (ta_npath.zero _))
        subst hk
        refine ⟨⟨.halt true, seen⟩, ta_nbpath.succ ?_ (ta_nbpath.zero _), rfl⟩
        exact ⟨⟨q, s, h, rfl⟩, hrel, rfl⟩
      | run q' s' h' =>
        rw [he] at hrel hrest
        -- 一步的 seen 更新
        set seen' := if s' = s then insert (Ta_Cfg.run q' s' h') seen else ∅ with hseen'
        have hstep : ta_nbrel NM w (⟨.run q s h, seen⟩ : Ta_BCfg Q n)
            ⟨.run q' s' h', seen'⟩ := by
          refine ⟨⟨q, s, h, rfl⟩, hrel, ?_⟩
          show (if s' = s then Ta_Cfg.run q' s' h' ∉ seen ∧
            seen' = insert (Ta_Cfg.run q' s' h') seen else seen' = ∅)
          by_cases hs : s' = s
          · rw [if_pos hs]
            refine ⟨?_, by rw [hseen', if_pos hs]⟩
            intro hmem
            exact hseen _ hmem ⟨1, le_rfl, by omega,
              ta_npath.succ hrel (ta_npath.zero _), by simpa using hrest⟩
          · rw [if_neg hs, hseen', if_neg hs]
        obtain ⟨b', hbpath, hb'⟩ := ih hrest
          (fun j hj hjpath => hmin (j + 1) (by omega) (ta_npath.succ hrel hjpath))
          (seen := seen') (ta_nbrel_binv NM w hbinv hstep) (by
            intro c' hc' hocc
            obtain ⟨i, hi1, hik, hpi, hprest⟩ := hocc
            by_cases hs : s' = s
            · rw [hseen', if_pos hs, Finset.mem_insert] at hc'
              cases hc' with
              | inl hc' =>
                -- 段首 e 在剩余路径中再现：删段得更短接受路径
                subst hc'
                have hshort : ta_npath NM w (k + 1 - i) (.run q s h) (.halt true) := by
                  have := ta_npath_trans NM w (ta_npath.succ hrel (ta_npath.zero _)) hprest
                  rwa [show 1 + (k - i) = k + 1 - i by omega] at this
                exact hmin _ (by omega) hshort
              | inr hc' =>
                exact hseen c' hc' ⟨i + 1, by omega, by omega,
                  by have := ta_npath_trans NM w (ta_npath.succ hrel (ta_npath.zero _)) hpi
                     rwa [show 1 + i = i + 1 by omega] at this,
                  by rwa [show k + 1 - (i + 1) = k - i by omega]⟩
            · rw [hseen', if_neg hs] at hc'
              simp at hc')
        exact ⟨b', ta_nbpath.succ hstep hbpath, hb'⟩

/-- 主定理（非确定推广）：接受 ⟹ 存在长度
`≤ n * (|Q|+1) + |Q| + 1` 的接受路径（显著动作数 `O(n)`）。 -/
theorem ta_nondet_bounded (c : Ta_Cfg Q n) :
    ta_naccepts NM w c ↔
      ∃ k ≤ n * (Fintype.card Q + 1) + Fintype.card Q + 1,
        ta_npath NM w k c (.halt true) := by
  classical
  constructor
  · intro hacc
    obtain ⟨k, hk⟩ : ∃ k, ta_npath NM w k c (.halt true) := hacc
    -- 取最短接受路径长度
    set k₀ := Nat.find (p := fun k => ta_npath NM w k c (.halt true)) ⟨k, hk⟩ with hk₀
    have hpath : ta_npath NM w k₀ c (.halt true) :=
      Nat.find_spec (p := fun k => ta_npath NM w k c (.halt true)) ⟨k, hk⟩
    have hmin : ∀ j < k₀, ¬ ta_npath NM w j c (.halt true) :=
      fun j hj => Nat.find_min (p := fun k => ta_npath NM w k c (.halt true)) ⟨k, hk⟩ hj
    refine ⟨k₀, ?_, hpath⟩
    -- 沿最短路径维护 seen，势函数界长度
    obtain ⟨b', hbpath, hb'⟩ := ta_nbpath_of_minimal NM w hpath hmin
      (seen := (ta_binit c).seen) (ta_binv_init c) (by
        intro c' hc' hocc
        obtain ⟨i, hi1, hik, hpi, hprest⟩ := hocc
        unfold ta_binit at hc'
        cases c with
        | halt b => simp at hc'
        | run q s h =>
          cases h with
          | succ h => simp at hc'
          | zero =>
            simp at hc'
            subst hc'
            exact hmin (k₀ - i) (by omega) hprest)
    have hpot0 : ta_bpot (ta_binit c) ≤ n * (Fintype.card Q + 1) + Fintype.card Q + 1 :=
      ta_bpot_init_le c
    have hpot' : ta_bpot b' = 0 := by unfold ta_bpot; rw [hb']
    -- ta_binit c 与 ⟨c, (ta_binit c).seen⟩ 是同一配置
    have hinit : (⟨c, (ta_binit c).seen⟩ : Ta_BCfg Q n) = ta_binit c := by
      rfl
    rw [hinit] at hbpath
    have hlen := ta_nbpath_length_le NM w (ta_binv_init c) hbpath
    omega
  · rintro ⟨k, -, hk⟩
    show ∃ k, ta_npath NM w k c (.halt true)
    exact ⟨k, hk⟩

end Ta
