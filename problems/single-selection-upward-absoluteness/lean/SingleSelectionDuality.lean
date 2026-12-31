/-
形式化范围：小题狂做 single-selection-upward-absoluteness 原文的初等骨架，
完全按原文 §1–§3 路线：
  §1 见证树引理：后缀封闭的逆序历史树无无穷枝 ⟺ 一步扩张关系良基
     （原文以秩函数表述，此处以 WellFounded 表述，二者为同一绝对性质）；
  §2 强可数扇紧性游戏与对偶邻域游戏的策略双向转换
     （σ 获胜 ⟺ 对偶 I 策略 η 获胜），含 R_h 论证与存储历史递归；
  §3 Rothberger 游戏与 point-open 游戏的策略双向转换
     （σ 获胜 ⟺ 对偶 I 策略 ξ 获胜），含 R_h 论证与基开集模拟；
  对偶策略获胜 ⟺ 每个见证树 T_U（ resp. T_z）扩张关系良基，
     即原文 §1 指认的向上绝对性载体。
对偶机制本身是 Galvin / Clontz 的经典结果（原文已注明），此处形式化的是
原文给出的显式策略转换与见证树刻画。

编码说明：有限历史以逆序表存储（最新一步在表头），策略是逆序历史的
函数；对局 hist a n = [a (n-1), …, a 0]。原文在 M 中固定良序取最小
见证，此处在证明内用选择公理取见证（choose），无 noncomputable 定义、
无构造实例。§2 不需 B 是基的任何假设（任意集族 B 与点 x 即可）；
§3 只需 B 覆盖 X（原文基假设的实际用处），开集以「每点有基邻域含于
其中」编码，σ 的合法性/获胜只对开覆盖陈述，与原文一致。

未做：传递模型 M⊆N 之间的向上绝对性本身、强迫、0♯/PFA 语境
（Mathlib 无内模型 machinery；此处证明的是原文论证中与模型无关的
全部初等部分：转换只用到有限历史与旧见证，获胜性等价于见证树良基）。
-/
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.Choose

namespace Ssa

variable {X D : Type*} {B : Set (Set X)} {x : X}

/-- 逆序有限历史：`ssa_hist a n = [a (n-1), …, a 0]`。 -/
def ssa_hist {α : Type*} (a : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => a n :: ssa_hist a n

theorem ssa_hist_length {α : Type*} (a : ℕ → α) (n : ℕ) :
    (ssa_hist a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ssa_hist, ih]

/-- 历史在 m 处切分：后段是平移序列的历史，前段是原历史。 -/
theorem ssa_hist_split {α : Type*} (a : ℕ → α) (m k : ℕ) :
    ssa_hist a (m + k) = ssa_hist (fun i => a (m + i)) k ++ ssa_hist a m := by
  induction k with
  | zero => simp [ssa_hist]
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 from by omega]
    simp [ssa_hist, ih]

/-- 历史的分解唯一性：`hist a n = l ++ b :: t` 蕴含 t、b 是第 |t| 步的
历史与回应。 -/
theorem ssa_hist_decomp {α : Type*} {a : ℕ → α} {n : ℕ} {l t : List α} {b : α}
    (h : ssa_hist a n = l ++ b :: t) :
    t = ssa_hist a t.length ∧ b = a t.length := by
  have hlen : n = (t.length + 1) + l.length := by
    have hc := congrArg List.length h
    simp [ssa_hist_length] at hc
    omega
  rw [hlen, ssa_hist_split] at h
  obtain ⟨-, h2⟩ := List.append_inj h (ssa_hist_length _ _)
  simp only [ssa_hist, List.cons.injEq] at h2
  exact ⟨h2.2.symm, h2.1.symm⟩

/-- 沿逆序历史递归存储：新回应 a 与已存历史算出新存入元，存于表头。
原文 §2、§3 的「stored history」递归。 -/
def ssa_store {α β : Type*} (f : List β → α → β) : List α → List β
  | [] => []
  | a :: s => f (ssa_store f s) a :: ssa_store f s

/-- 模拟引理：逐步由存储历史算出的回应序列，其历史恰为存储历史。 -/
theorem ssa_store_hist {α β : Type*} (f : List β → α → β) (a : ℕ → α) (n : ℕ) :
    ssa_hist (fun k => f (ssa_store f (ssa_hist a k)) (a k)) n
      = ssa_store f (ssa_hist a n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ssa_hist, ssa_store, ih]

/-! ### §1 见证树：无无穷枝 ⟺ 扩张关系良基 -/

theorem ssa_wf_no_desc {α : Type*} {r : α → α → Prop} (hwf : WellFounded r) :
    ¬ ∃ f : ℕ → α, ∀ n, r (f (n + 1)) (f n) := by
  rintro ⟨f, hf⟩
  have key : ∀ a, Acc r a → ∀ f : ℕ → α, f 0 = a →
      (∀ n, r (f (n + 1)) (f n)) → False := by
    intro a ha
    induction ha with
    | intro a _ ih =>
      intro f hf0 hf
      exact ih (f 1) (hf0 ▸ hf 0) (fun n => f (n + 1)) rfl (fun n => hf (n + 1))
  exact key (f 0) (hwf.apply _) f rfl hf

theorem ssa_desc_of_not_wf {α : Type*} {r : α → α → Prop}
    (h : ¬ WellFounded r) : ∃ f : ℕ → α, ∀ n, r (f (n + 1)) (f n) := by
  have hex : ∃ a, ¬ Acc r a := by
    by_contra hc
    push Not at hc
    exact h ⟨hc⟩
  obtain ⟨a₀, ha₀⟩ := hex
  have step : ∀ a : {a // ¬ Acc r a}, ∃ b : {a // ¬ Acc r a}, r b.1 a.1 := by
    rintro ⟨a, ha⟩
    by_contra hc
    push Not at hc
    exact ha (Acc.intro a fun y hy => by
      by_contra hy'
      exact hc ⟨y, hy'⟩ hy)
  choose g hg using step
  exact ⟨fun n => (g^[n] ⟨a₀, ha₀⟩).1, fun n => by
    have hgn := hg (g^[n] ⟨a₀, ha₀⟩)
    simpa [Function.iterate_succ_apply'] using hgn⟩

/-- 以 l 的逆序为前段的序列，其 |l| 步历史恰为 l。 -/
theorem ssa_hist_reverse {l : List D} {a : ℕ → D}
    (h : ∀ i (hi : i < l.length), a i = l.reverse[i]'(by
      rw [List.length_reverse]; exact hi)) :
    ssa_hist a l.length = l := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih =>
    have hlen : (c :: l).length = l.length + 1 := rfl
    rw [hlen]
    simp only [ssa_hist]
    have hhead : a l.length = c := by
      rw [h l.length (by simp)]
      simp
    have htail : ssa_hist a l.length = l := ih (a := a) (fun i hi => by
      rw [h i (by simp; omega)]
      simp only [List.reverse_cons]
      exact List.getElem_append_left (by simpa using hi))
    rw [hhead, htail]

/-- 原文 §1 引理：后缀封闭树无无穷枝 ⟺ 一步扩张关系良基。
良基性只涉及有限历史与旧见证，是原文向上绝对性的载体。 -/
theorem ssa_tree_wf_iff {T : Set (List D)}
    (hT : ∀ s ∈ T, ∀ l t, s = l ++ t → t ∈ T) :
    WellFounded (fun t s => s ∈ T ∧ ∃ a, t = a :: s) ↔
      ¬ ∃ d : ℕ → D, ∀ n, ssa_hist d n ∈ T := by
  constructor
  · intro hwf hbranch
    obtain ⟨d, hd⟩ := hbranch
    exact ssa_wf_no_desc hwf ⟨fun n => ssa_hist d n, fun n =>
      ⟨hd n, d n, rfl⟩⟩
  · intro hbranch
    by_contra hwf
    obtain ⟨f, hf⟩ := ssa_desc_of_not_wf hwf
    have hf' : ∀ n, ∃ a, f (n + 1) = a :: f n ∧ f n ∈ T :=
      fun n => ⟨(hf n).2.choose, (hf n).2.choose_spec, (hf n).1⟩
    choose a haf hfT using hf'
    -- f n = hist a n ++ f 0
    have hfn : ∀ n, f n = ssa_hist a n ++ f 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [haf n, ih]; rfl
    -- 枝 d：先走 f 0 的逆序，再走 a
    set L := (f 0).length with hL
    set d : ℕ → D := fun n =>
      if h : n < L then (f 0).reverse[n]'(by
        rw [List.length_reverse, ← hL]; exact h)
      else a (n - L) with hd
    have hdlt : ∀ i (hi : i < L),
        d i = (f 0).reverse[i]'(by rw [List.length_reverse, ← hL]; exact hi) :=
      fun i hi => dif_pos hi
    have hdge : ∀ n, d (L + n) = a n := by
      intro n
      simp [hd, Nat.add_sub_cancel_left]
    have hhistL : ssa_hist d L = f 0 := ssa_hist_reverse hdlt
    have hhist : ∀ n, ssa_hist d (L + n) = ssa_hist a n ++ f 0 := by
      intro n
      induction n with
      | zero => simpa [ssa_hist] using hhistL
      | succ n ih =>
        rw [show L + (n + 1) = (L + n) + 1 from by omega]
        simp only [ssa_hist]
        rw [hdge n, ih]
        rfl
    apply hbranch
    refine ⟨d, fun m => ?_⟩
    by_cases hm : m ≤ L
    · -- hist d m 是 f 0 的后缀
      have hsplit : f 0
          = ssa_hist (fun i => d (m + i)) (L - m) ++ ssa_hist d m := by
        have h1 : ssa_hist d L
            = ssa_hist (fun i => d (m + i)) (L - m) ++ ssa_hist d m := by
          conv_lhs => rw [show L = m + (L - m) from by omega]
          rw [ssa_hist_split]
        rwa [hhistL] at h1
      exact hT (f 0) (hfT 0) _ _ hsplit
    · obtain ⟨n, hn⟩ : ∃ n, m = L + n := ⟨m - L, by omega⟩
      rw [hn, hhist n, ← hfn n]
      exact hfT n

/-! ### §2 强可数扇紧性对偶 -/

/-- 正集：交 x 的每个基邻域（原文 §2；x 在闭包中等价表述）。 -/
def ssa_pos (B : Set (Set X)) (x : X) (A : Set X) : Prop :=
  ∀ U ∈ B, x ∈ U → (A ∩ U).Nonempty

theorem ssa_pos_univ : ssa_pos B x Set.univ :=
  fun _U _ hx => ⟨x, Set.mem_univ x, hx⟩

/-- 原游戏 II 策略合法性：对正集回应其中一点。 -/
def ssa_fan_legal (B : Set (Set X)) (x : X)
    (σ : List (Set X) → Set X → X) : Prop :=
  ∀ h A, ssa_pos B x A → σ h A ∈ A

/-- 原游戏 II 策略获胜：所选点集为正集。 -/
def ssa_fan_win (B : Set (Set X)) (x : X)
    (σ : List (Set X) → Set X → X) : Prop :=
  ∀ A : ℕ → Set X, (∀ n, ssa_pos B x (A n)) →
    ssa_pos B x (Set.range fun n => σ (ssa_hist A n) (A n))

/-- 对偶邻域游戏 I 策略合法性：每步给出 x 的基邻域。 -/
def ssa_dual_legal (B : Set (Set X)) (x : X) (η : List X → Set X) : Prop :=
  ∀ s, η s ∈ B ∧ x ∈ η s

/-- 对偶邻域游戏 I 策略获胜：对方所选点集为正集。 -/
def ssa_dual_win (B : Set (Set X)) (x : X) (η : List X → Set X) : Prop :=
  ∀ y : ℕ → X, (∀ n, y n ∈ η (ssa_hist y n)) → ssa_pos B x (Set.range y)

/-- 原文 §2 双向转换：II 在扇紧性游戏有获胜策略 ⟺ I 在对偶邻域游戏
有获胜策略。 -/
theorem ssa_fan_dual :
    (∃ σ, ssa_fan_legal B x σ ∧ ssa_fan_win B x σ) ↔
      ∃ η, ssa_dual_legal B x η ∧ ssa_dual_win B x η := by
  constructor
  · rintro ⟨σ, hσleg, hσwin⟩
    -- R_h = {σ(h⌢A) : A 正}；某基邻域含于 R_h（原文论证）
    have key : ∀ h : List (Set X), ∃ U, U ∈ B ∧ x ∈ U ∧
        U ⊆ {y | ∃ A, ssa_pos B x A ∧ σ h A = y} := by
      intro h
      by_contra hc
      push Not at hc
      have hpos : ssa_pos B x
          (Set.univ \ {y | ∃ A, ssa_pos B x A ∧ σ h A = y}) := by
        intro U hU hxU
        obtain ⟨y, hyU, hyR⟩ := Set.not_subset.mp (hc U hU hxU)
        exact ⟨y, ⟨Set.mem_univ y, hyR⟩, hyU⟩
      exact (hσleg h _ hpos).2 ⟨_, hpos, rfl⟩
    choose ηU hηU using key
    have hAch : ∀ (h : List (Set X)) (y : X), ∃ A, ssa_pos B x A ∧
        (y ∈ {y | ∃ A, ssa_pos B x A ∧ σ h A = y} → σ h A = y) := by
      intro h y
      by_cases hy : y ∈ {y | ∃ A, ssa_pos B x A ∧ σ h A = y}
      · obtain ⟨A, hA, hσA⟩ := hy
        exact ⟨A, hA, fun _ => hσA⟩
      · exact ⟨Set.univ, ssa_pos_univ, fun h' => absurd h' hy⟩
    choose Ach hAch using hAch
    refine ⟨fun s => ηU (ssa_store Ach s),
      fun s => ⟨(hηU _).1, (hηU _).2.1⟩, ?_⟩
    intro y hy
    have hwin := hσwin
      (fun n => Ach (ssa_store Ach (ssa_hist y n)) (y n))
      (fun n => (hAch _ _).1)
    have hr : (fun n => σ
        (ssa_hist (fun k => Ach (ssa_store Ach (ssa_hist y k)) (y k)) n)
        (Ach (ssa_store Ach (ssa_hist y n)) (y n))) = y := by
      funext n
      rw [ssa_store_hist]
      exact (hAch _ _).2 ((hηU _).2.2 (hy n))
    rwa [hr] at hwin
  · rintro ⟨η, hηleg, hηwin⟩
    have hpick : ∀ (s : List X) (A : Set X), ∃ y,
        ssa_pos B x A → y ∈ A ∧ y ∈ η s := by
      intro s A
      by_cases hA : ssa_pos B x A
      · obtain ⟨y, hyA, hyη⟩ := hA (η s) (hηleg s).1 (hηleg s).2
        exact ⟨y, fun _ => ⟨hyA, hyη⟩⟩
      · exact ⟨x, fun h => absurd h hA⟩
    choose pick hpick using hpick
    refine ⟨fun h A => pick (ssa_store pick h) A,
      fun h A hA => ((hpick _ A) hA).1, ?_⟩
    intro A hA
    refine hηwin (fun n => pick (ssa_store pick (ssa_hist A n)) (A n)) (fun n => ?_)
    rw [ssa_store_hist]
    exact ((hpick _ (A n)) (hA n)).2

/-- 对偶游戏见证树 T_U（原文 §2）：合法且避开 U 的逆序历史。 -/
def ssa_fan_tree (η : List X → Set X) (U : Set X) : Set (List X) :=
  {s | ∀ l a t, s = l ++ a :: t → a ∈ η t ∧ a ∉ U}

theorem ssa_fan_tree_suffix (η : List X → Set X) (U : Set X) :
    ∀ s ∈ ssa_fan_tree η U, ∀ l t, s = l ++ t → t ∈ ssa_fan_tree η U := by
  intro s hs l t hst l' a t' ht
  exact hs (l ++ l') a t' (by rw [hst, ht, List.append_assoc])

/-- η 获胜 ⟺ 每个见证树 T_U 扩张关系良基（原文 §1–§2 转移机制）。 -/
theorem ssa_dual_win_iff_wf (η : List X → Set X) :
    ssa_dual_win B x η ↔ ∀ U ∈ B, x ∈ U →
      WellFounded (fun t s => s ∈ ssa_fan_tree η U ∧ ∃ a, t = a :: s) := by
  constructor
  · intro hwin U hU hxU
    rw [ssa_tree_wf_iff (ssa_fan_tree_suffix η U)]
    rintro ⟨y, hy⟩
    have hleg : ∀ k, y k ∈ η (ssa_hist y k) :=
      fun k => (hy (k + 1) [] (y k) (ssa_hist y k) rfl).1
    have hmiss : ∀ k, y k ∉ U :=
      fun k => (hy (k + 1) [] (y k) (ssa_hist y k) rfl).2
    obtain ⟨z, hzrange, hzU⟩ := hwin y hleg U hU hxU
    obtain ⟨k, hk⟩ := hzrange
    exact hmiss k (hk ▸ hzU)
  · intro hwf y hy U hU hxU
    by_contra hcon
    have hbranch : ∃ d, ∀ n, ssa_hist d n ∈ ssa_fan_tree η U := by
      refine ⟨y, fun n l a t hst => ?_⟩
      obtain ⟨ht, ha⟩ := ssa_hist_decomp hst
      generalize t.length = k at ht ha
      rw [ht, ha]
      exact ⟨hy k, fun haU => hcon ⟨y k, ⟨k, rfl⟩, haU⟩⟩
    exact (ssa_tree_wf_iff (ssa_fan_tree_suffix η U)).mp
      (hwf U hU hxU) hbranch

/-! ### §3 Rothberger / point-open 对偶 -/

/-- 基生成的开集：每点有含于其中的基邻域。 -/
def ssa_open (B : Set (Set X)) (V : Set X) : Prop :=
  ∀ p ∈ V, ∃ U ∈ B, p ∈ U ∧ U ⊆ V

/-- 覆盖。 -/
def ssa_cover (C : Set (Set X)) : Prop := ∀ p, ∃ V ∈ C, p ∈ V

/-- Rothberger 游戏 II 策略合法性：对开覆盖回应其中一元。 -/
def ssa_roth_legal (B : Set (Set X))
    (σ : List (Set (Set X)) → Set (Set X) → Set X) : Prop :=
  ∀ h C, ssa_cover C → (∀ V ∈ C, ssa_open B V) → σ h C ∈ C

/-- Rothberger 游戏 II 策略获胜：所选开集覆盖 X。 -/
def ssa_roth_win (B : Set (Set X))
    (σ : List (Set (Set X)) → Set (Set X) → Set X) : Prop :=
  ∀ C : ℕ → Set (Set X), (∀ n, ssa_cover (C n)) →
    (∀ n, ∀ V ∈ C n, ssa_open B V) →
    ∀ p, ∃ n, p ∈ σ (ssa_hist C n) (C n)

/-- point-open 游戏 I 策略获胜：对方所选基开集覆盖 X。 -/
def ssa_point_win (B : Set (Set X)) (ξ : List (Set X) → X) : Prop :=
  ∀ U : ℕ → Set X, (∀ n, U n ∈ B ∧ ξ (ssa_hist U n) ∈ U n) →
    ∀ p, ∃ n, p ∈ U n

/-- 原文 §3 双向转换：II 在 Rothberger 游戏有获胜策略 ⟺ I 在
point-open 游戏有获胜策略（只需 B 覆盖 X）。 -/
theorem ssa_roth_dual (hB : ∀ p, ∃ U ∈ B, p ∈ U) :
    (∃ σ, ssa_roth_legal B σ ∧ ssa_roth_win B σ) ↔
      ∃ ξ, ssa_point_win B ξ := by
  constructor
  · rintro ⟨σ, hσleg, hσwin⟩
    -- R_h = {σ(h⌢C) : C 为基覆盖}；某点 p 的基邻域全在 R_h 中
    have key : ∀ h : List (Set (Set X)), ∃ p, ∀ U ∈ B, p ∈ U →
        U ∈ {U | ∃ C, ssa_cover C ∧ (∀ V ∈ C, V ∈ B) ∧ σ h C = U} := by
      intro h
      by_contra hc
      push Not at hc
      set C₀ : Set (Set X) :=
        {U | U ∈ B ∧ U ∉ {U | ∃ C, ssa_cover C ∧ (∀ V ∈ C, V ∈ B) ∧ σ h C = U}}
        with hC₀
      have hcover : ssa_cover C₀ := by
        intro p
        obtain ⟨U, hU, hpU, hUR⟩ := hc p
        exact ⟨U, ⟨hU, hUR⟩, hpU⟩
      have hmem : σ h C₀ ∈ C₀ := hσleg h C₀ hcover (fun V hV p hp =>
        ⟨V, hV.1, hp, Set.Subset.rfl⟩)
      exact hmem.2 ⟨C₀, hcover, fun V hV => hV.1, rfl⟩
    choose ξpt hξpt using key
    have hCch : ∀ (h : List (Set (Set X))) (U : Set X), ∃ C, ssa_cover C ∧
        (∀ V ∈ C, V ∈ B) ∧
        (U ∈ {U | ∃ C, ssa_cover C ∧ (∀ V ∈ C, V ∈ B) ∧ σ h C = U} →
          σ h C = U) := by
      intro h U
      by_cases hU : U ∈ {U | ∃ C, ssa_cover C ∧ (∀ V ∈ C, V ∈ B) ∧ σ h C = U}
      · obtain ⟨C, hC, hCB, hσC⟩ := hU
        exact ⟨C, hC, hCB, fun _ => hσC⟩
      · exact ⟨B, hB, fun V hV => hV, fun h' => absurd h' hU⟩
    choose Cch hCch using hCch
    refine ⟨fun s => ξpt (ssa_store Cch s), ?_⟩
    intro U hU p
    obtain ⟨n, hn⟩ := hσwin
      (fun k => Cch (ssa_store Cch (ssa_hist U k)) (U k))
      (fun k => (hCch _ _).1)
      (fun k V hV q hq => ⟨V, (hCch _ _).2.1 V hV, hq, Set.Subset.rfl⟩) p
    refine ⟨n, ?_⟩
    rw [ssa_store_hist] at hn
    rwa [(hCch _ _).2.2 (hξpt _ (U n) (hU n).1 (hU n).2)] at hn
  · rintro ⟨ξ, hξwin⟩
    have hpickU : ∀ (s : List (Set X)) (C : Set (Set X)), ∃ U, U ∈ B ∧
        ξ s ∈ U ∧ (ssa_cover C → (∀ V ∈ C, ssa_open B V) →
          ∃ V ∈ C, U ⊆ V) := by
      intro s C
      by_cases hC : ssa_cover C ∧ ∀ V ∈ C, ssa_open B V
      · obtain ⟨V, hV, hpV⟩ := hC.1 (ξ s)
        obtain ⟨U, hU, hpU, hUV⟩ := hC.2 V hV (ξ s) hpV
        exact ⟨U, hU, hpU, fun _ _ => ⟨V, hV, hUV⟩⟩
      · obtain ⟨U, hU, hpU⟩ := hB (ξ s)
        exact ⟨U, hU, hpU, fun hc ho => absurd ⟨hc, ho⟩ hC⟩
    choose pickU hpickU using hpickU
    have hVch : ∀ (s : List (Set X)) (C : Set (Set X)), ∃ V,
        ssa_cover C → (∀ V' ∈ C, ssa_open B V') → V ∈ C ∧ pickU s C ⊆ V := by
      intro s C
      by_cases hC : ssa_cover C ∧ ∀ V ∈ C, ssa_open B V
      · obtain ⟨V, hV, hUV⟩ := (hpickU s C).2.2 hC.1 hC.2
        exact ⟨V, fun _ _ => ⟨hV, hUV⟩⟩
      · exact ⟨∅, fun hc ho => absurd ⟨hc, ho⟩ hC⟩
    choose Vch hVch using hVch
    refine ⟨fun h C => Vch (ssa_store pickU h) C,
      fun h C hc ho => ((hVch _ C) hc ho).1, ?_⟩
    intro C hC ho p
    obtain ⟨n, hn⟩ := hξwin
      (fun k => pickU (ssa_store pickU (ssa_hist C k)) (C k))
      (fun k => ⟨(hpickU _ _).1, by
        rw [ssa_store_hist]
        exact (hpickU _ _).2.1⟩) p
    exact ⟨n, ((hVch _ (C n)) (hC n) (ho n)).2 hn⟩

/-- point-open 游戏见证树 T_z（原文 §3）：合法且避开 z 的逆序历史。 -/
def ssa_point_tree (B : Set (Set X)) (ξ : List (Set X) → X) (z : X) :
    Set (List (Set X)) :=
  {s | ∀ l U t, s = l ++ U :: t → U ∈ B ∧ ξ t ∈ U ∧ z ∉ U}

theorem ssa_point_tree_suffix (ξ : List (Set X) → X) (z : X) :
    ∀ s ∈ ssa_point_tree B ξ z, ∀ l t, s = l ++ t →
      t ∈ ssa_point_tree B ξ z := by
  intro s hs l t hst l' U t' ht
  exact hs (l ++ l') U t' (by rw [hst, ht, List.append_assoc])

/-- ξ 获胜 ⟺ 每个见证树 T_z 扩张关系良基（原文 §1、§3 转移机制）。 -/
theorem ssa_point_win_iff_wf (ξ : List (Set X) → X) :
    ssa_point_win B ξ ↔ ∀ z,
      WellFounded (fun t s => s ∈ ssa_point_tree B ξ z ∧ ∃ U, t = U :: s) := by
  constructor
  · intro hwin z
    rw [ssa_tree_wf_iff (ssa_point_tree_suffix ξ z)]
    rintro ⟨U, hU⟩
    have hleg : ∀ k, U k ∈ B ∧ ξ (ssa_hist U k) ∈ U k :=
      fun k => ⟨(hU (k + 1) [] (U k) (ssa_hist U k) rfl).1,
        (hU (k + 1) [] (U k) (ssa_hist U k) rfl).2.1⟩
    have hmiss : ∀ k, z ∉ U k :=
      fun k => (hU (k + 1) [] (U k) (ssa_hist U k) rfl).2.2
    obtain ⟨k, hk⟩ := hwin U hleg z
    exact hmiss k hk
  · intro hwf U hU p
    by_contra hcon
    push Not at hcon
    have hbranch : ∃ d, ∀ n, ssa_hist d n ∈ ssa_point_tree B ξ p := by
      refine ⟨U, fun n l V t hst => ?_⟩
      obtain ⟨ht, hV⟩ := ssa_hist_decomp hst
      generalize t.length = k at ht hV
      rw [ht, hV]
      exact ⟨(hU k).1, (hU k).2, hcon k⟩
    exact (ssa_tree_wf_iff (ssa_point_tree_suffix ξ p)).mp
      (hwf p) hbranch

end Ssa
