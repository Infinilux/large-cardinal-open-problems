import Mathlib.Tactic

/-!
# 单个二元关系编码有限元谓词：图编码与解码

形式化范围：原文 §1。固定元数 `k` 与 `k` 元谓词 `P`（以 `Fin k → A`
为元组），按原文构造有向图 `G(P)`：有限个标记 `m_0, m_T, m_1, …, m_k,
m_P`（线性序 `s ≤ t` 时 `m_s → m_t`，含自环），每 `a ∈ A` 一个原顶点，
每元组一个元组顶点，每元组每坐标一个槽顶点；边恰为原文所列。证明原文
的解码断言：标记恰为带自环的顶点且由其入邻域（即序中位置）唯一确定；
三个 sort 由到指定标记的边刻画；元组顶点在每槽 sort 有唯一出邻槽顶点，
槽顶点有唯一出邻原顶点给出该坐标；元组由其全部坐标唯一确定，槽顶点由
槽号与唯一入邻元组顶点唯一确定；原顶点 sort 上由图恢复的谓词恰为 `P`。

未做部分：§2 同域双射 `σ_M` 与算术恢复、§3 理论 `T_E` 与可计算非标准
模型、§4 来源审计；一阶可定义性本身不形式化（无 FO 语法），原文的
「FO 可定义」在此落实为上述图论刻画性质；可计算性未做。
-/

namespace Tg

variable {A : Type*} {k : ℕ}

/-- 标记指标：`0 = m_0`，`1 = m_T`，`2 + i = m_{i+1}`，`k + 2 = m_P`。 -/
abbrev tg_Mk (k : ℕ) := Fin (k + 3)

def tg_m0 : tg_Mk k := ⟨0, by omega⟩
def tg_mT : tg_Mk k := ⟨1, by omega⟩
def tg_mi (i : Fin k) : tg_Mk k := ⟨i.val + 2, by have h := i.isLt; omega⟩
def tg_mP : tg_Mk k := ⟨k + 2, by omega⟩

/-- 顶点：标记、原顶点、元组顶点、槽顶点（槽号与所属元组）。 -/
abbrev tg_V (A : Type*) (k : ℕ) :=
  tg_Mk k ⊕ A ⊕ (Fin k → A) ⊕ (Fin k × (Fin k → A))

def tg_mk (s : tg_Mk k) : tg_V A k := Sum.inl s
def tg_orig (a : A) : tg_V A k := Sum.inr (Sum.inl a)
def tg_tup (u : Fin k → A) : tg_V A k := Sum.inr (Sum.inr (Sum.inl u))
def tg_slot (i : Fin k) (u : Fin k → A) : tg_V A k :=
  Sum.inr (Sum.inr (Sum.inr (i, u)))

/-- 边关系，恰为原文所列七类。 -/
def tg_E (P : (Fin k → A) → Prop) (x y : tg_V A k) : Prop :=
  (∃ s t, x = tg_mk s ∧ y = tg_mk t ∧ s ≤ t) ∨
  (∃ a, x = tg_orig a ∧ y = tg_mk tg_m0) ∨
  (∃ u, x = tg_tup u ∧ y = tg_mk tg_mT) ∨
  (∃ u, x = tg_tup u ∧ y = tg_mk tg_mP ∧ P u) ∨
  (∃ u i, x = tg_tup u ∧ y = tg_slot i u) ∨
  (∃ i u, x = tg_slot i u ∧ y = tg_mk (tg_mi i)) ∨
  (∃ i u, x = tg_slot i u ∧ y = tg_orig (u i))

variable {P : (Fin k → A) → Prop}

/- 标记两两不同所需的指标事实。 -/
private lemma tg_m0_ne_mT : (tg_m0 : tg_Mk k) ≠ tg_mT := by
  simp [tg_m0, tg_mT]
private lemma tg_m0_ne_mP : (tg_m0 : tg_Mk k) ≠ tg_mP := by
  simp [tg_m0, tg_mP]
private lemma tg_mT_ne_mP : (tg_mT : tg_Mk k) ≠ tg_mP := by
  simp [tg_mT, tg_mP]
private lemma tg_m0_ne_mi (i : Fin k) : (tg_m0 : tg_Mk k) ≠ tg_mi i := by
  simp [tg_m0, tg_mi]
private lemma tg_mT_ne_mi (i : Fin k) : (tg_mT : tg_Mk k) ≠ tg_mi i := by
  simp [tg_mT, tg_mi]
private lemma tg_mi_inj {i j : Fin k} (h : tg_mi i = tg_mi j) : i = j := by
  have h' := congrArg Fin.val h
  simp [tg_mi] at h'
  exact Fin.ext h'

/-- 标记间边恰为序。 -/
theorem tg_E_mk_mk {s t : tg_Mk k} :
    tg_E P (tg_mk s) (tg_mk t) ↔ s ≤ t := by
  constructor
  · rintro (⟨s', t', h1, h2, h⟩ | ⟨a, h1, h2⟩ | ⟨u, h1, h2⟩ | ⟨u, h1, h2, -⟩ |
      ⟨u, i, h1, h2⟩ | ⟨i, u, h1, h2⟩ | ⟨i, u, h1, h2⟩) <;>
      simp [tg_mk, tg_orig, tg_tup, tg_slot] at h1 h2
    · rw [h1, h2]; exact h
  · intro h; exact Or.inl ⟨s, t, rfl, rfl, h⟩

/-- 标记恰为带自环的顶点。 -/
theorem tg_loop_iff {x : tg_V A k} :
    tg_E P x x ↔ ∃ s, x = tg_mk s := by
  constructor
  · rintro (⟨s, t, h1, -, -⟩ | ⟨a, h1, h2⟩ | ⟨u, h1, h2⟩ |
      ⟨u, h1, h2, -⟩ | ⟨u, i, h1, h2⟩ | ⟨i, u, h1, h2⟩ | ⟨i, u, h1, h2⟩)
    · exact ⟨s, h1⟩
    all_goals rw [h1] at h2; simp [tg_mk, tg_orig, tg_tup, tg_slot] at h2
  · rintro ⟨s, rfl⟩; exact tg_E_mk_mk.mpr le_rfl

/-- 每个标记由其入邻域唯一确定（即由序中位置确定）。 -/
theorem tg_mk_eq_of_in_nbr {s t : tg_Mk k}
    (h : ∀ y, tg_E P y (tg_mk s) ↔ tg_E P y (tg_mk t)) : s = t := by
  have h1 : s ≤ t := tg_E_mk_mk.mp ((h (tg_mk s)).mp (tg_E_mk_mk.mpr le_rfl))
  have h2 : t ≤ s := tg_E_mk_mk.mp ((h (tg_mk t)).mpr (tg_E_mk_mk.mpr le_rfl))
  exact le_antisymm h1 h2

/-- 图内 sort 谓词：无自环且有边到指定标记。 -/
def tg_isOrig (P : (Fin k → A) → Prop) (x : tg_V A k) : Prop :=
  ¬ tg_E P x x ∧ tg_E P x (tg_mk tg_m0)
def tg_isTup (P : (Fin k → A) → Prop) (x : tg_V A k) : Prop :=
  ¬ tg_E P x x ∧ tg_E P x (tg_mk tg_mT)
def tg_isSlot (P : (Fin k → A) → Prop) (i : Fin k) (x : tg_V A k) : Prop :=
  ¬ tg_E P x x ∧ tg_E P x (tg_mk (tg_mi i))

private lemma tg_not_loop_orig (a : A) : ¬ tg_E P (tg_orig a) (tg_orig a) := by
  rw [tg_loop_iff]; rintro ⟨s, h⟩; simp [tg_mk, tg_orig] at h
private lemma tg_not_loop_tup (u : Fin k → A) :
    ¬ tg_E P (tg_tup u) (tg_tup u) := by
  rw [tg_loop_iff]; rintro ⟨s, h⟩; simp [tg_mk, tg_tup] at h
private lemma tg_not_loop_slot (i : Fin k) (u : Fin k → A) :
    ¬ tg_E P (tg_slot i u) (tg_slot i u) := by
  rw [tg_loop_iff]; rintro ⟨s, h⟩; simp [tg_mk, tg_slot] at h

/-- 到标记的边反演：源的 sort 与目标标记的全部可能。 -/
private lemma tg_E_mk_inv {x : tg_V A k} {t : tg_Mk k}
    (h : tg_E P x (tg_mk t)) :
    (∃ s, x = tg_mk s ∧ s ≤ t) ∨ (∃ a, x = tg_orig a ∧ t = tg_m0) ∨
    (∃ u, x = tg_tup u ∧ t = tg_mT) ∨
    (∃ u, x = tg_tup u ∧ t = tg_mP ∧ P u) ∨
    (∃ i u, x = tg_slot i u ∧ t = tg_mi i) := by
  rcases h with ⟨s, t', h1, h2, hle⟩ | ⟨a, h1, h2⟩ | ⟨u, h1, h2⟩ |
    ⟨u, h1, h2, hP⟩ | ⟨u, i, -, h2⟩ | ⟨i, u, h1, h2⟩ | ⟨i, u, -, h2⟩
  · simp [tg_mk] at h2; exact Or.inl ⟨s, h1, h2 ▸ hle⟩
  · simp [tg_mk] at h2; exact Or.inr (Or.inl ⟨a, h1, h2⟩)
  · simp [tg_mk] at h2; exact Or.inr (Or.inr (Or.inl ⟨u, h1, h2⟩))
  · simp [tg_mk] at h2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, h1, h2, hP⟩)))
  · simp [tg_mk, tg_slot] at h2
  · simp [tg_mk] at h2
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, u, h1, h2⟩)))
  · simp [tg_mk, tg_orig] at h2

/-- 原顶点 sort 的图内刻画。 -/
theorem tg_isOrig_iff {x : tg_V A k} :
    tg_isOrig P x ↔ ∃ a, x = tg_orig a := by
  constructor
  · rintro ⟨hloop, hE⟩
    rcases tg_E_mk_inv hE with ⟨s, rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨u, rfl, h⟩ |
      ⟨u, rfl, h, -⟩ | ⟨i, u, rfl, h⟩
    · exact absurd (tg_E_mk_mk.mpr le_rfl) hloop
    · exact ⟨a, rfl⟩
    · exact absurd h tg_m0_ne_mT
    · exact absurd h tg_m0_ne_mP
    · exact absurd h (tg_m0_ne_mi i)
  · rintro ⟨a, rfl⟩
    exact ⟨tg_not_loop_orig a, Or.inr (Or.inl ⟨a, rfl, rfl⟩)⟩

/-- 元组顶点 sort 的图内刻画。 -/
theorem tg_isTup_iff {x : tg_V A k} :
    tg_isTup P x ↔ ∃ u, x = tg_tup u := by
  constructor
  · rintro ⟨hloop, hE⟩
    rcases tg_E_mk_inv hE with ⟨s, rfl, -⟩ | ⟨a, rfl, h⟩ | ⟨u, rfl, -⟩ |
      ⟨u, rfl, h, -⟩ | ⟨i, u, rfl, h⟩
    · exact absurd (tg_E_mk_mk.mpr le_rfl) hloop
    · exact absurd h.symm tg_m0_ne_mT
    · exact ⟨u, rfl⟩
    · exact absurd h tg_mT_ne_mP
    · exact absurd h (tg_mT_ne_mi i)
  · rintro ⟨u, rfl⟩
    exact ⟨tg_not_loop_tup u,
      Or.inr (Or.inr (Or.inl ⟨u, rfl, rfl⟩))⟩

/-- 槽顶点 sort 的图内刻画。 -/
theorem tg_isSlot_iff {i : Fin k} {x : tg_V A k} :
    tg_isSlot P i x ↔ ∃ u, x = tg_slot i u := by
  constructor
  · rintro ⟨hloop, hE⟩
    rcases tg_E_mk_inv hE with ⟨s, rfl, -⟩ | ⟨a, rfl, h⟩ | ⟨u, rfl, h⟩ |
      ⟨u, rfl, h, -⟩ | ⟨j, u, rfl, h⟩
    · exact absurd (tg_E_mk_mk.mpr le_rfl) hloop
    · exact absurd h.symm (tg_m0_ne_mi i)
    · exact absurd h.symm (tg_mT_ne_mi i)
    · simp [tg_mP, tg_mi] at h; omega
    · have : j = i := tg_mi_inj h.symm
      exact ⟨u, by rw [this]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨tg_not_loop_slot i u,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, u, rfl, rfl⟩)))))⟩

/-- 每顶点恰属一个 sort（标记、原、元组、某槽）。 -/
theorem tg_sort_cases (x : tg_V A k) :
    (∃ s, x = tg_mk s) ∨ tg_isOrig P x ∨ tg_isTup P x ∨
    ∃ i, tg_isSlot P i x := by
  rcases x with s | a | u | ⟨i, u⟩
  · exact Or.inl ⟨s, rfl⟩
  · exact Or.inr (Or.inl (tg_isOrig_iff.mpr ⟨a, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl (tg_isTup_iff.mpr ⟨u, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr ⟨i, tg_isSlot_iff.mpr ⟨u, rfl⟩⟩))

/-- 元组顶点到槽顶点的边反演。 -/
private lemma tg_E_tup_slot_inv {u w : Fin k → A} {j : Fin k}
    (h : tg_E P (tg_tup u) (tg_slot j w)) : w = u := by
  rcases h with ⟨s, t, h1, h2, -⟩ | ⟨a, h1, h2⟩ | ⟨u', h1, h2⟩ |
    ⟨u', h1, h2, -⟩ | ⟨u', i, h1, h2⟩ | ⟨i, u', h1, h2⟩ | ⟨i, u', h1, h2⟩ <;>
    simp [tg_mk, tg_orig, tg_tup, tg_slot] at h1 h2
  · exact h2.2.trans h1.symm

/-- 元组顶点在每槽 sort 有唯一出邻槽顶点。 -/
theorem tg_tup_slot_unique (u : Fin k → A) (i : Fin k) :
    ∃! s, tg_E P (tg_tup u) s ∧ tg_isSlot P i s := by
  refine ⟨tg_slot i u, ⟨?_, tg_isSlot_iff.mpr ⟨u, rfl⟩⟩, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, i, rfl, rfl⟩))))
  · rintro s ⟨hE, hslot⟩
    obtain ⟨w, rfl⟩ := tg_isSlot_iff.mp hslot
    rw [tg_E_tup_slot_inv hE]

/-- 槽顶点到原顶点的边反演。 -/
private lemma tg_E_slot_orig_inv {i : Fin k} {u : Fin k → A} {a : A}
    (h : tg_E P (tg_slot i u) (tg_orig a)) : a = u i := by
  rcases h with ⟨s, t, h1, h2, -⟩ | ⟨a', h1, h2⟩ | ⟨u', h1, h2⟩ |
    ⟨u', h1, h2, -⟩ | ⟨u', j, h1, h2⟩ | ⟨j, u', h1, h2⟩ | ⟨j, u', h1, h2⟩ <;>
    simp [tg_mk, tg_orig, tg_tup, tg_slot] at h1 h2
  · obtain ⟨rfl, rfl⟩ := h1; exact h2

/-- 槽顶点有唯一出邻原顶点，即其坐标。 -/
theorem tg_slot_orig_unique (i : Fin k) (u : Fin k → A) :
    ∃! o, tg_E P (tg_slot i u) o ∧ tg_isOrig P o := by
  refine ⟨tg_orig (u i), ⟨?_, tg_isOrig_iff.mpr ⟨u i, rfl⟩⟩, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, u, rfl, rfl⟩)))))
  · rintro o ⟨hE, horig⟩
    obtain ⟨a, rfl⟩ := tg_isOrig_iff.mp horig
    rw [tg_E_slot_orig_inv hE]

/-- 图内坐标谓词：`t` 的第 `i` 坐标为 `a`。 -/
def tg_coord (P : (Fin k → A) → Prop) (t : tg_V A k) (i : Fin k)
    (a : A) : Prop :=
  ∃ s, tg_E P t s ∧ tg_isSlot P i s ∧ tg_E P s (tg_orig a)

/-- 元组顶点的坐标恰为元组坐标。 -/
theorem tg_coord_tup {u : Fin k → A} {i : Fin k} {a : A} :
    tg_coord P (tg_tup u) i a ↔ a = u i := by
  constructor
  · rintro ⟨s, hE, hslot, hE'⟩
    obtain ⟨w, rfl⟩ := tg_isSlot_iff.mp hslot
    rw [tg_E_tup_slot_inv hE] at hE'
    exact tg_E_slot_orig_inv hE'
  · intro h
    exact ⟨tg_slot i u,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, i, rfl, rfl⟩)))),
      tg_isSlot_iff.mpr ⟨u, rfl⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, u, rfl, congrArg tg_orig h⟩)))))⟩

/-- 元组顶点由其全部坐标唯一确定。 -/
theorem tg_tup_eq_of_coord {u w : Fin k → A}
    (h : ∀ i a, tg_coord P (tg_tup u) i a ↔ tg_coord P (tg_tup w) i a) :
    u = w := by
  funext i
  exact tg_coord_tup.mp ((h i (u i)).mp (tg_coord_tup.mpr rfl))

/-- 槽顶点由槽号与唯一入邻元组顶点唯一确定。 -/
theorem tg_slot_in_unique (i : Fin k) (u : Fin k → A) :
    ∃! t, tg_isTup P t ∧ tg_E P t (tg_slot i u) := by
  refine ⟨tg_tup u, ⟨tg_isTup_iff.mpr ⟨u, rfl⟩, ?_⟩, ?_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, i, rfl, rfl⟩))))
  · rintro t ⟨htup, hE⟩
    obtain ⟨w, rfl⟩ := tg_isTup_iff.mp htup
    rw [tg_E_tup_slot_inv hE]

/-- 元组顶点到 `m_P` 的边恰编码 `P`。 -/
theorem tg_E_tup_mP {u : Fin k → A} :
    tg_E P (tg_tup u) (tg_mk tg_mP) ↔ P u := by
  constructor
  · intro h
    rcases tg_E_mk_inv h with ⟨s, h1, -⟩ | ⟨a, h1, -⟩ | ⟨w, h1, h2⟩ |
      ⟨w, h1, -, hP⟩ | ⟨i, w, h1, -⟩ <;>
      simp [tg_mk, tg_orig, tg_tup, tg_slot] at h1
    · exact absurd h2 (Ne.symm tg_mT_ne_mP)
    · rwa [← h1] at hP
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, rfl, rfl, h⟩)))

/-- 图内恢复的谓词：存在坐标为 `u` 且有边到 `m_P` 的元组顶点。 -/
def tg_P' (P : (Fin k → A) → Prop) (u : Fin k → A) : Prop :=
  ∃ t, tg_isTup P t ∧ (∀ i, tg_coord P t i (u i)) ∧
    tg_E P t (tg_mk tg_mP)

/-- 恢复的谓词恰为原谓词 `P`。 -/
theorem tg_P'_iff (u : Fin k → A) : tg_P' P u ↔ P u := by
  constructor
  · rintro ⟨t, htup, hcoord, hE⟩
    obtain ⟨w, rfl⟩ := tg_isTup_iff.mp htup
    have hwu : w = u := by
      funext i
      exact (tg_coord_tup.mp (hcoord i)).symm
    subst hwu
    exact tg_E_tup_mP.mp hE
  · intro h
    exact ⟨tg_tup u, tg_isTup_iff.mpr ⟨u, rfl⟩,
      fun i => tg_coord_tup.mpr rfl, tg_E_tup_mP.mpr h⟩

end Tg
