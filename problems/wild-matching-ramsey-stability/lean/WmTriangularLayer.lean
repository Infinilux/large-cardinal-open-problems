import Mathlib.Tactic

/-!
# Wild-matching Ramsey：Lemma 2 的三角形情形（双层构造）

形式化范围：原文 `TriangularCoreStability.md` §2 中 `H = K₃` 的情形。
给定无单色三角形的旧色染色 `α : V → V → C`，在双层顶点集 `V × Bool`
上构造新染色：同层边沿用 `α`（记为 `some i`），跨层边用新色 `none`，
竖直边 `(x, false) — (x, true)` 声明为 wild（可用作任意颜色）。
证明 wild 边构成完美匹配，且新染色无单色可用三角形：新色可用边必跨层，
三点两两跨层不可能（新色图二部）；旧色可用边或同层或 wild，
三角形若含 wild 边则另两边迫使矛盾（跨层两边共点、不能同为匹配边），
若不含 wild 边则三点同层、投影回 `α` 的单色三角形。
由此按原文定义即得 `r_M(K₃; k) ≥ 2r(K₃; k-1) - 1` 的构造一步。

参数取最弱强度：`α` 不假设对称性，三角形按循环方向 `x→y→z→x` 陈述；
`V`、`C` 为任意类型。

未做：一般非二部 matching-immune 图 `H` 的 Lemma 2、Ramsey 数
`r` 与 `r_M` 本身的定义、Lemma 3 的 2-core 比较、Theorem 1。
-/

namespace Wm

variable {V C : Type*}

/-- 无单色三角形：相异三点循环三边不同时同色。 -/
def wm_TriFree (α : V → V → C) : Prop :=
  ∀ x y z : V, x ≠ y → y ≠ z → z ≠ x →
    ¬ (α x y = α y z ∧ α y z = α z x)

/-- 边 `x — y` 在颜色 `i` 下可用：wild，或本身染 `i`。 -/
def wm_Usable (β : V → V → C) (w : V → V → Prop) (i : C) (x y : V) : Prop :=
  w x y ∨ β x y = i

/-- 无单色可用三角形：任一颜色下相异三点三边不同时可用。 -/
def wm_NoMonoTri (β : V → V → C) (w : V → V → Prop) : Prop :=
  ∀ (x y z : V) (i : C), x ≠ y → y ≠ z → z ≠ x →
    ¬ (wm_Usable β w i x y ∧ wm_Usable β w i y z ∧ wm_Usable β w i z x)

/-- 匹配：每点至多一个 wild 邻居。 -/
def wm_IsMatching (w : V → V → Prop) : Prop :=
  ∀ x y z : V, w x y → w x z → y = z

/-- 双层染色：同层沿用旧色 `α`，跨层用新色 `none`。 -/
def wm_layerColor (α : V → V → C) : V × Bool → V × Bool → Option C :=
  fun p q => if p.2 = q.2 then some (α p.1 q.1) else none

/-- wild 边：同坐标、异层的竖直边。 -/
def wm_wild : V × Bool → V × Bool → Prop :=
  fun p q => p.1 = q.1 ∧ p.2 ≠ q.2

theorem wm_wild_symm {p q : V × Bool} (h : wm_wild p q) : wm_wild q p :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

/-- Bool 三值：`a ≠ b` 且 `b ≠ c` 则 `a = c`。 -/
theorem wm_bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- wild 边构成匹配：同点的两个 wild 邻居坐标、层都相同。 -/
theorem wm_wild_matching : wm_IsMatching (wm_wild (V := V)) := fun _p _q _r hq hr =>
  Prod.ext (hq.1.symm.trans hr.1) (wm_bool_eq_of_ne_ne (Ne.symm hq.2) hr.2)

/-- wild 边是完美匹配：每点与对层同坐标点 wild 相连。 -/
theorem wm_wild_partner (p : V × Bool) : wm_wild p (p.1, !p.2) := by
  refine ⟨rfl, ?_⟩
  cases p.2 <;> simp

/-- 旧色可用边分类：同层且 `α` 染该色，或为 wild 边。 -/
theorem wm_usable_some {α : V → V → C} {i : C} {p q : V × Bool} :
    wm_Usable (wm_layerColor α) wm_wild (some i) p q ↔
      (p.2 = q.2 ∧ α p.1 q.1 = i) ∨ wm_wild p q := by
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · by_cases e : p.2 = q.2
      · refine Or.inl ⟨e, ?_⟩
        simpa [wm_layerColor, e] using h
      · simp [wm_layerColor, e] at h
  · rintro (⟨e, h⟩ | h)
    · exact Or.inr (by simp [wm_layerColor, e, h])
    · exact Or.inl h

/-- 新色可用边必跨层：wild 边跨层，非 wild 的新色边也跨层。 -/
theorem wm_usable_none_layer_ne {α : V → V → C} {p q : V × Bool}
    (h : wm_Usable (wm_layerColor α) wm_wild none p q) : p.2 ≠ q.2 := by
  rcases h with h | h
  · exact h.2
  · intro e
    simp [wm_layerColor, e] at h

/-- 三角形含一条 wild 边时旧色不可用：另两边若 wild 则共点两匹配边
迫使端点重合，若同层则层等式链与 wild 边跨层矛盾。 -/
theorem wm_wild_edge_absurd {α : V → V → C} {i : C} {p q r : V × Bool}
    (hqr : q ≠ r) (hrp : r ≠ p) (hw : wm_wild p q)
    (h2 : wm_Usable (wm_layerColor α) wm_wild (some i) q r)
    (h3 : wm_Usable (wm_layerColor α) wm_wild (some i) r p) : False := by
  rcases wm_usable_some.mp h2 with ⟨e2, -⟩ | hw2
  · rcases wm_usable_some.mp h3 with ⟨e3, -⟩ | hw3
    · exact hw.2 (by rw [← e3, ← e2])
    · exact hqr (wm_wild_matching p r q (wm_wild_symm hw3) hw).symm
  · exact hrp (wm_wild_matching q r p hw2 (wm_wild_symm hw))

/-- 主定理（Lemma 2 三角形情形的构造一步）：`α` 无单色三角形，
则双层染色配 wild 竖直匹配无单色可用三角形。 -/
theorem wm_noMonoTri_layer {α : V → V → C} (hα : wm_TriFree α) :
    wm_NoMonoTri (wm_layerColor α) wm_wild := by
  intro p q r i hpq hqr hrp ⟨h1, h2, h3⟩
  cases i with
  | none =>
    -- 新色：三边两两跨层，Bool 三值不可能两两不同。
    have e1 := wm_usable_none_layer_ne h1
    have e2 := wm_usable_none_layer_ne h2
    have e3 := wm_usable_none_layer_ne h3
    exact e3 (wm_bool_eq_of_ne_ne e1 e2).symm
  | some i =>
    by_cases hw : wm_wild p q ∨ wm_wild q r ∨ wm_wild r p
    · rcases hw with hw | hw | hw
      · exact wm_wild_edge_absurd hqr hrp hw h2 h3
      · exact wm_wild_edge_absurd hrp hpq hw h3 h1
      · exact wm_wild_edge_absurd hpq hqr hw h1 h2
    · -- 无 wild 边：三边同层，投影回 α 的单色三角形。
      have n1 : ¬ wm_wild p q := fun h => hw (Or.inl h)
      have n2 : ¬ wm_wild q r := fun h => hw (Or.inr (Or.inl h))
      have n3 : ¬ wm_wild r p := fun h => hw (Or.inr (Or.inr h))
      rcases wm_usable_some.mp h1 with ⟨e1, a1⟩ | hw1
      · rcases wm_usable_some.mp h2 with ⟨e2, a2⟩ | hw2
        · rcases wm_usable_some.mp h3 with ⟨e3, a3⟩ | hw3
          · have d1 : p.1 ≠ q.1 := fun e => hpq (Prod.ext e e1)
            have d2 : q.1 ≠ r.1 := fun e => hqr (Prod.ext e e2)
            have d3 : r.1 ≠ p.1 := fun e => hrp (Prod.ext e e3)
            exact hα p.1 q.1 r.1 d1 d2 d3 ⟨a1.trans a2.symm, a2.trans a3.symm⟩
          · exact n3 hw3
        · exact n2 hw2
      · exact n1 hw1

end Wm
