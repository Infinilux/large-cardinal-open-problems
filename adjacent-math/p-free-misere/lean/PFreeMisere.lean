import Mathlib.Tactic

/-!
# 无整数 universe 中的字面 𝒫-free 比较（整题）

原文：`adjacent-math/p-free-misere/paper/IntegerFreeComparison.md`
（Infinilux/xiaoti-kuangzuo），对 Huntemann–Maciosowski–Milley
Open Problem 4.1 的文献审计。原文明确声明这**不是新解**：
Davies–Miller–Milley（2025，arXiv:2506.05257 §5）已指出字面
𝒫-free 的 dicot 形式只有零、无 1 的 universe 中字面 𝒫-free
子群平凡。本文件按原文路线形式化其全部结论：

* misère 结局：0 的结局 𝒩、1 的 ℛ、1̄ 的 ℒ、* 的 𝒫；
* **引理**：每个非零短形式都有 1、1̄、* 之一为子局面；
* **推论**：不含字面 1、1̄ 的遗传集 A 满足 pf(A) ⊆ {0}，
  且 0 ∈ A 时取等（𝒫-free 指每个子局面的结局都不是 𝒫）；
* 无整数 universe 排除 1 与 1̄：含其一则由共轭得另一、
  由加法得全部整数形式；dicot universe 是无整数 universe 的
  具体实例，故 pf(U) = {0}；
* 递归比较判定：G, H ∈ pf(U) 时二者都是零形式、G ≥ H；
  pf(U) 成员判定即字面零测试；模 pf(U) 比较任意短形式等价于
  递归计算 misère 结局后在结局偏序中比较，且可判定。

**编码**：短形式是左右选项的有限列表。原文把重复的相同选项
视为同一，故「是 1」等用形状谓词（`OneShape` 等）表述：
相应侧非空、选项全为零形式、另一侧空（* 为两侧皆然）。
在重复选项等同下这正是字面形式 1、1̄、*；整数形式取
1 的迭代和及其共轭。原文引理用最小生日子局面，此处用
结构归纳做同一归纳下降；结局、共轭用结构递归，加法用
大小（`pf_size`）做良基递归，均为可计算定义。

无 `sorry`，无自定义公理。
-/

namespace PFreeMisere

/-- 有限短 partizan 形式：左右选项的有限列表。 -/
inductive Game where
  | mk (L R : List Game)

/-- 左选项。 -/
def Game.left : Game → List Game
  | .mk L _ => L

/-- 右选项。 -/
def Game.right : Game → List Game
  | .mk _ R => R

/-- 形式的结构归纳：证 `{L | R}` 的性质可假设 L、R 中每个
选项都满足。`Game` 是嵌套归纳类型，`induction` 战术不能
直接用；这是其递归子在列表 motive 取「每个成员满足 P」
时的形态。 -/
theorem Game.induction' {P : Game → Prop}
    (h : ∀ L R : List Game,
      (∀ g ∈ L, P g) → (∀ g ∈ R, P g) → P (.mk L R)) :
    ∀ G : Game, P G :=
  fun G => Game.rec (motive_1 := P)
    (motive_2 := fun L => ∀ g ∈ L, P g)
    h
    (fun g hg => by simp at hg)
    (fun _ _ ihHead ihTail g hg =>
      match List.mem_cons.mp hg with
      | Or.inl rfl => ihHead
      | Or.inr hgt => ihTail g hgt)
    G

/-- 零形式 `0 = {|}`。 -/
def zero : Game := .mk [] []

/-- `1 = {0|}`。 -/
def one : Game := .mk [zero] []

/-- `1̄ = {|0}`。 -/
def negOne : Game := .mk [] [zero]

/-- `* = {0|0}`。 -/
def star : Game := .mk [zero] [zero]

/-- 非零：至少有一个选项。 -/
def Nonzero (G : Game) : Prop :=
  G.left ≠ [] ∨ G.right ≠ []

/-- 不是非零形式即零形式。 -/
theorem eq_zero_of_not_nonzero {G : Game} (h : ¬ Nonzero G) :
    G = zero := by
  cases G with
  | mk L R =>
    simp only [Nonzero, Game.left, Game.right, not_or, ne_eq,
      not_not] at h
    simp [zero, h.1, h.2]

/-- `H` 是 `G` 的子局面：`H = G`，或 `H` 是 `G` 的某个
选项的子局面。 -/
inductive Subposition : Game → Game → Prop where
  | refl (G : Game) : Subposition G G
  | ofOption {H g G : Game} :
      (g ∈ G.left ∨ g ∈ G.right) → Subposition H g →
      Subposition H G

/-- 选项的子局面也是原形式的子局面。 -/
theorem Subposition.of_option {H g G : Game}
    (hg : g ∈ G.left ∨ g ∈ G.right) (h : Subposition H g) :
    Subposition H G :=
  Subposition.ofOption hg h

/-- 零形式的子局面只有自身。 -/
theorem eq_zero_of_subposition_zero {H : Game}
    (h : Subposition H zero) : H = zero := by
  cases h with
  | refl => rfl
  | ofOption hopt _ =>
    simp [zero, Game.left, Game.right] at hopt

/-- `1 = {0|}` 的形状（重复选项等同）：左选项非空且全为
零形式，无右选项。 -/
def OneShape (G : Game) : Prop :=
  G.left ≠ [] ∧ (∀ g ∈ G.left, g = zero) ∧ G.right = []

/-- `1̄ = {|0}` 的形状：右选项非空且全为零形式，
无左选项。 -/
def NegOneShape (G : Game) : Prop :=
  G.left = [] ∧ G.right ≠ [] ∧ (∀ g ∈ G.right, g = zero)

/-- `* = {0|0}` 的形状：两侧选项非空且全为零形式。 -/
def StarShape (G : Game) : Prop :=
  G.left ≠ [] ∧ (∀ g ∈ G.left, g = zero) ∧
    G.right ≠ [] ∧ (∀ g ∈ G.right, g = zero)

theorem oneShape_one : OneShape one := by
  refine ⟨?_, ?_, rfl⟩ <;> simp [one, Game.left]

theorem negOneShape_negOne : NegOneShape negOne := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [negOne, Game.right]

theorem starShape_star : StarShape star := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [star, Game.left, Game.right]

/-- **引理**（原文）：每个非零短形式 `G` 都有 1、1̄、*
之一为子局面。

结构归纳：某选项非零则对它用归纳假设；否则每个选项都是
零形式，`G` 本身按两侧是否非空取三形状之一。这是原文
最小生日论证的结构递归版。 -/
theorem exists_minimal_subposition :
    ∀ G : Game, Nonzero G →
      ∃ H, Subposition H G ∧
        (OneShape H ∨ NegOneShape H ∨ StarShape H) := by
  apply Game.induction'
  intro L R ihL ihR hG
  by_cases hL : ∃ g ∈ L, Nonzero g
  · obtain ⟨g, hgL, hg⟩ := hL
    obtain ⟨H, hsub, hshape⟩ := ihL g hgL hg
    exact ⟨H, Subposition.ofOption (Or.inl hgL) hsub, hshape⟩
  · by_cases hR : ∃ g ∈ R, Nonzero g
    · obtain ⟨g, hgR, hg⟩ := hR
      obtain ⟨H, hsub, hshape⟩ := ihR g hgR hg
      exact ⟨H, Subposition.ofOption (Or.inr hgR) hsub, hshape⟩
    · -- 每个选项都是零形式；`G` 本身是 1、1̄ 或 *。
      have hall : ∀ (l : List Game), (∀ g ∈ l, ¬ Nonzero g) →
          ∀ g ∈ l, g = zero := by
        intro l hl g hg
        by_contra hne
        exact hl g hg (by
          cases g with
          | mk l' r' =>
            by_cases hl' : l' = []
            · right
              simp only [Game.right]
              intro hr'
              exact hne (by simp [zero, hl', hr'])
            · left
              simp only [Game.left]
              exact hl')
      have hallL : ∀ g ∈ L, g = zero :=
        hall L (fun g hg h => hL ⟨g, hg, h⟩)
      have hallR : ∀ g ∈ R, g = zero :=
        hall R (fun g hg h => hR ⟨g, hg, h⟩)
      refine ⟨.mk L R, Subposition.refl _, ?_⟩
      by_cases hLne : L = []
      · -- `G` 非零，故 `R` 非空：形状 1̄。
        have hRne : R ≠ [] := by
          rcases hG with h | h
          · exact absurd hLne h
          · exact h
        exact Or.inr (Or.inl ⟨hLne, hRne, hallR⟩)
      · by_cases hRne : R = []
        · exact Or.inl ⟨hLne, hallL, hRne⟩
        · exact Or.inr (Or.inr ⟨hLne, hallL, hRne, hallR⟩)

/-- 遗传集：含其每个成员的每个选项。 -/
def Hereditary (A : Set Game) : Prop :=
  ∀ G ∈ A, ∀ g, (g ∈ G.left ∨ g ∈ G.right) → g ∈ A

/-- 遗传集成员的子局面仍在集内。 -/
theorem mem_of_subposition {A : Set Game} (hA : Hereditary A)
    {H G : Game} (hsub : Subposition H G) (hG : G ∈ A) :
    H ∈ A := by
  induction hsub with
  | refl => exact hG
  | ofOption hopt _ ih => exact ih (hA _ hG _ hopt)

/-- **推论**（结构部分）：不含字面 1、1̄ 的遗传集 `A` 中，
每个非零 `G ∈ A` 都有 `*` 子局面，且该子局面在 `A` 中。 -/
theorem exists_star_subposition {A : Set Game} (hA : Hereditary A)
    (h1 : ∀ G ∈ A, ¬ OneShape G)
    (h1bar : ∀ G ∈ A, ¬ NegOneShape G)
    {G : Game} (hG : G ∈ A) (hne : Nonzero G) :
    ∃ H ∈ A, Subposition H G ∧ StarShape H := by
  obtain ⟨H, hsub, hshape⟩ := exists_minimal_subposition G hne
  have hHA : H ∈ A := mem_of_subposition hA hsub hG
  refine ⟨H, hHA, hsub, ?_⟩
  rcases hshape with h | h | h
  · exact absurd h (h1 H hHA)
  · exact absurd h (h1bar H hHA)
  · exact h

/-! ## misère 结局 -/

/-- 形式的大小（节点数），供加法良基递归。 -/
def pf_size : Game → ℕ
  | .mk L R => 1 + (L.map pf_size).sum + (R.map pf_size).sum

theorem pf_size_pos (G : Game) : 0 < pf_size G := by
  cases G with
  | mk L R => rw [pf_size]; omega

/-- 选项的大小严格小于原形式。 -/
theorem pf_size_option_lt {g G : Game}
    (h : g ∈ G.left ∨ g ∈ G.right) : pf_size g < pf_size G := by
  cases G with
  | mk L R =>
    simp only [Game.left, Game.right] at h
    rw [pf_size]
    have hle : ∀ l : List Game, g ∈ l →
        pf_size g ≤ (l.map pf_size).sum := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hl with rfl | hl
        · omega
        · have := ih hl; omega
    rcases h with h | h <;> have := hle _ h <;> omega

/-- misère 胜负对：`(左先手时左胜, 右先手时左胜)`。
无路可走者胜：左先手而无左选项则左胜；否则左选一个
右先手时左仍胜的选项。右先手而无右选项则右胜（左负）；
否则右选使左负的选项，故左胜当且仅当每个右选项在
左先手时都使左胜。结构递归，可计算。 -/
def pf_wins : Game → Bool × Bool
  | .mk L R =>
      (L.isEmpty || L.any (fun g => (pf_wins g).2),
       !R.isEmpty && R.all (fun g => (pf_wins g).1))

theorem pf_wins_mk (L R : List Game) :
    pf_wins (.mk L R) =
      (L.isEmpty || L.any (fun g => (pf_wins g).2),
       !R.isEmpty && R.all (fun g => (pf_wins g).1)) := by
  rw [pf_wins]

theorem pf_wins_fst (G : Game) :
    (pf_wins G).1 =
      (G.left.isEmpty || G.left.any (fun g => (pf_wins g).2)) := by
  cases G with
  | mk L R => rw [pf_wins_mk]; rfl

theorem pf_wins_snd (G : Game) :
    (pf_wins G).2 =
      (!G.right.isEmpty && G.right.all (fun g => (pf_wins g).1)) := by
  cases G with
  | mk L R => rw [pf_wins_mk]; rfl

/-- misère 结局类：`N` 先手胜、`L` 左胜、`R` 右胜、
`P` 后手胜。 -/
inductive Outcome where
  | N | L | R | P
deriving DecidableEq

/-- 由胜负对读出结局类：`(真,真)=ℒ`、`(假,假)=ℛ`、
`(真,假)=𝒩`、`(假,真)=𝒫`。 -/
def pf_outcome (G : Game) : Outcome :=
  match pf_wins G with
  | (true, true) => .L
  | (false, false) => .R
  | (true, false) => .N
  | (false, true) => .P

theorem pf_wins_zero : pf_wins zero = (true, false) := by
  rw [zero, pf_wins_mk]; rfl

/-- 0 的结局是 𝒩：先手无路可走而胜。 -/
theorem pf_outcome_zero : pf_outcome zero = .N := by
  simp [pf_outcome, pf_wins_zero]

theorem pf_wins_one : pf_wins one = (false, false) := by
  rw [one, pf_wins_mk]
  simp [pf_wins_zero]

/-- 1 的结局是 ℛ。 -/
theorem pf_outcome_one : pf_outcome one = .R := by
  simp [pf_outcome, pf_wins_one]

theorem pf_wins_negOne : pf_wins negOne = (true, true) := by
  rw [negOne, pf_wins_mk]
  simp [pf_wins_zero]

/-- 1̄ 的结局是 ℒ。 -/
theorem pf_outcome_negOne : pf_outcome negOne = .L := by
  simp [pf_outcome, pf_wins_negOne]

theorem pf_wins_star : pf_wins star = (false, true) := by
  rw [star, pf_wins_mk]
  simp [pf_wins_zero]

/-- * 的结局是 𝒫：先手只能走到零形式，后手无路可走而胜。 -/
theorem pf_outcome_star : pf_outcome star = .P := by
  simp [pf_outcome, pf_wins_star]

theorem pf_isEmpty_false_of_ne_nil {l : List Game} (h : l ≠ []) :
    l.isEmpty = false := by
  cases he : l.isEmpty with
  | false => rfl
  | true => exact absurd (List.isEmpty_iff.mp he) h

/-- 1 形状的结局是 ℛ。 -/
theorem pf_outcome_of_oneShape {G : Game} (h : OneShape G) :
    pf_outcome G = .R := by
  obtain ⟨hL, hall, hR⟩ := h
  have hf : (pf_wins G).1 = false := by
    rw [pf_wins_fst]
    have hempty : G.left.isEmpty = false :=
      pf_isEmpty_false_of_ne_nil hL
    have hany : G.left.any (fun g => (pf_wins g).2) = false := by
      rw [List.any_eq_false]
      intro g hg
      simp [hall g hg, pf_wins_zero]
    simp [hempty, hany]
  have hs : (pf_wins G).2 = false := by
    rw [pf_wins_snd, hR]; rfl
  have hw : pf_wins G = (false, false) := Prod.ext hf hs
  simp [pf_outcome, hw]

/-- 1̄ 形状的结局是 ℒ。 -/
theorem pf_outcome_of_negOneShape {G : Game}
    (h : NegOneShape G) : pf_outcome G = .L := by
  obtain ⟨hL, hR, hall⟩ := h
  have hf : (pf_wins G).1 = true := by
    rw [pf_wins_fst, hL]; rfl
  have hs : (pf_wins G).2 = true := by
    rw [pf_wins_snd]
    have hempty : G.right.isEmpty = false :=
      pf_isEmpty_false_of_ne_nil hR
    have hall' : G.right.all (fun g => (pf_wins g).1) = true := by
      rw [List.all_eq_true]
      intro g hg
      simp [hall g hg, pf_wins_zero]
    simp [hempty, hall']
  have hw : pf_wins G = (true, true) := Prod.ext hf hs
  simp [pf_outcome, hw]

/-- * 形状的结局是 𝒫。 -/
theorem pf_outcome_of_starShape {G : Game} (h : StarShape G) :
    pf_outcome G = .P := by
  obtain ⟨hL, hallL, hR, hallR⟩ := h
  have hf : (pf_wins G).1 = false := by
    rw [pf_wins_fst]
    have hempty : G.left.isEmpty = false :=
      pf_isEmpty_false_of_ne_nil hL
    have hany : G.left.any (fun g => (pf_wins g).2) = false := by
      rw [List.any_eq_false]
      intro g hg
      simp [hallL g hg, pf_wins_zero]
    simp [hempty, hany]
  have hs : (pf_wins G).2 = true := by
    rw [pf_wins_snd]
    have hempty : G.right.isEmpty = false :=
      pf_isEmpty_false_of_ne_nil hR
    have hall' : G.right.all (fun g => (pf_wins g).1) = true := by
      rw [List.all_eq_true]
      intro g hg
      rw [hallR g hg, pf_wins_zero]
    simp [hempty, hall']
  have hw : pf_wins G = (false, true) := Prod.ext hf hs
  simp [pf_outcome, hw]

/-! ## 𝒫-free 与推论 -/

/-- 字面 𝒫-free：每个子局面的结局都不是 𝒫（原文 p. 4
定义，区别于「等于某个 𝒫-free 形式」的约定）。 -/
def pf_free (G : Game) : Prop :=
  ∀ H, Subposition H G → pf_outcome H ≠ .P

/-- `pf(A)`：`A` 中字面 𝒫-free 的形式。 -/
def pf_of (A : Set Game) : Set Game :=
  {G | G ∈ A ∧ pf_free G}

theorem pf_free_zero : pf_free zero := by
  intro H hH
  rw [eq_zero_of_subposition_zero hH, pf_outcome_zero]
  decide

/-- **推论**：不含字面 1、1̄ 的遗传集 `A` 满足
`pf(A) ⊆ {0}`。非零成员有 * 子局面，其结局 𝒫 与
𝒫-free 矛盾。 -/
theorem pf_subset {A : Set Game} (hA : Hereditary A)
    (h1 : ∀ G ∈ A, ¬ OneShape G)
    (h1bar : ∀ G ∈ A, ¬ NegOneShape G) :
    pf_of A ⊆ {zero} := by
  intro G hG
  obtain ⟨hGA, hfree⟩ := hG
  by_contra hne
  have hnonzero : Nonzero G := by
    by_contra h
    exact hne (by simp [eq_zero_of_not_nonzero h])
  obtain ⟨H, -, hsub, hstar⟩ :=
    exists_star_subposition hA h1 h1bar hGA hnonzero
  exact hfree H hsub (pf_outcome_of_starShape hstar)

/-- 若再有 `0 ∈ A`，则 `pf(A) = {0}`。 -/
theorem pf_eq {A : Set Game} (hA : Hereditary A)
    (h1 : ∀ G ∈ A, ¬ OneShape G)
    (h1bar : ∀ G ∈ A, ¬ NegOneShape G)
    (h0 : zero ∈ A) :
    pf_of A = {zero} :=
  Set.Subset.antisymm (pf_subset hA h1 h1bar)
    (by intro G hG
        simp only [Set.mem_singleton_iff] at hG
        exact ⟨hG ▸ h0, hG ▸ pf_free_zero⟩)

/-! ## 共轭、加法、整数形式 -/

/-- 共轭：左右互换（递归地）。 -/
def pf_conj : Game → Game
  | .mk L R => .mk (R.map pf_conj) (L.map pf_conj)

theorem pf_conj_mk (L R : List Game) :
    pf_conj (.mk L R) = .mk (R.map pf_conj) (L.map pf_conj) := by
  rw [pf_conj]

theorem pf_conj_left (G : Game) :
    (pf_conj G).left = G.right.map pf_conj := by
  cases G with
  | mk L R => rw [pf_conj_mk]; rfl

theorem pf_conj_right (G : Game) :
    (pf_conj G).right = G.left.map pf_conj := by
  cases G with
  | mk L R => rw [pf_conj_mk]; rfl

theorem pf_conj_zero : pf_conj zero = zero := by
  rw [zero, pf_conj_mk]; rfl

theorem pf_conj_one : pf_conj one = negOne := by
  rw [one, pf_conj_mk]
  simp [negOne, pf_conj_zero]

theorem pf_conj_negOne : pf_conj negOne = one := by
  rw [negOne, pf_conj_mk]
  simp [one, pf_conj_zero]

/-- 子局面在共轭下保持。 -/
theorem pf_subposition_conj {H G : Game}
    (h : Subposition H G) : Subposition (pf_conj H) (pf_conj G) := by
  induction h with
  | refl => exact Subposition.refl _
  | ofOption hopt _ ih =>
    apply Subposition.ofOption _ ih
    rcases hopt with hopt | hopt
    · right
      rw [pf_conj_right]
      exact List.mem_map.mpr ⟨_, hopt, rfl⟩
    · left
      rw [pf_conj_left]
      exact List.mem_map.mpr ⟨_, hopt, rfl⟩

/-- 共轭的子局面都是子局面的共轭。 -/
theorem pf_subposition_conj_inv {K X : Game}
    (h : Subposition K X) :
    ∀ G, X = pf_conj G →
      ∃ H, Subposition H G ∧ K = pf_conj H := by
  induction h with
  | refl =>
    intro G' hG'
    exact ⟨G', Subposition.refl _, hG'⟩
  | ofOption hopt _ ih =>
    intro G hG
    subst hG
    rcases hopt with hopt | hopt
    · rw [pf_conj_left, List.mem_map] at hopt
      obtain ⟨a, ha, rfl⟩ := hopt
      obtain ⟨H, hH, rfl⟩ := ih a rfl
      exact ⟨H, Subposition.ofOption (Or.inr ha) hH, rfl⟩
    · rw [pf_conj_right, List.mem_map] at hopt
      obtain ⟨a, ha, rfl⟩ := hopt
      obtain ⟨H, hH, rfl⟩ := ih a rfl
      exact ⟨H, Subposition.ofOption (Or.inl ha) hH, rfl⟩

/-- 析取和（加法）：`{Gᴸ+H, G+Hᴸ | Gᴿ+H, G+Hᴿ}`，
按大小之和良基递归。 -/
def pf_add : Game → Game → Game
  | .mk L R, .mk L' R' =>
      .mk ((L.attach.map fun x => pf_add x.1 (.mk L' R')) ++
            (L'.attach.map fun x => pf_add (.mk L R) x.1))
          ((R.attach.map fun x => pf_add x.1 (.mk L' R')) ++
            (R'.attach.map fun x => pf_add (.mk L R) x.1))
termination_by G H => pf_size G + pf_size H
decreasing_by
  all_goals
    have hx := x.2
    first
      | (have h := pf_size_option_lt (G := Game.mk L R)
          (Or.inl hx); omega)
      | (have h := pf_size_option_lt (G := Game.mk L R)
          (Or.inr hx); omega)
      | (have h := pf_size_option_lt (G := Game.mk L' R')
          (Or.inl hx); omega)
      | (have h := pf_size_option_lt (G := Game.mk L' R')
          (Or.inr hx); omega)

theorem pf_add_mk (L R L' R' : List Game) :
    pf_add (.mk L R) (.mk L' R') =
      .mk ((L.attach.map fun x => pf_add x.1 (.mk L' R')) ++
            (L'.attach.map fun x => pf_add (.mk L R) x.1))
          ((R.attach.map fun x => pf_add x.1 (.mk L' R')) ++
            (R'.attach.map fun x => pf_add (.mk L R) x.1)) := by
  rw [pf_add]

/-- 和的左选项刻画。 -/
theorem pf_add_left_mem {g G H : Game} :
    g ∈ (pf_add G H).left ↔
      (∃ a ∈ G.left, g = pf_add a H) ∨
        (∃ b ∈ H.left, g = pf_add G b) := by
  cases G with
  | mk L R =>
    cases H with
    | mk L' R' =>
      simp only [pf_add_mk, Game.left, List.mem_append,
        List.mem_map, List.mem_attach, Subtype.exists,
        exists_prop, true_and]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨b, hb, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨b, hb, rfl⟩

/-- 和的右选项刻画。 -/
theorem pf_add_right_mem {g G H : Game} :
    g ∈ (pf_add G H).right ↔
      (∃ a ∈ G.right, g = pf_add a H) ∨
        (∃ b ∈ H.right, g = pf_add G b) := by
  cases G with
  | mk L R =>
    cases H with
    | mk L' R' =>
      simp only [pf_add_mk, Game.right, List.mem_append,
        List.mem_map, List.mem_attach, Subtype.exists,
        exists_prop, true_and]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨b, hb, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨b, hb, rfl⟩

theorem pf_add_left_eq_nil {G H : Game} :
    (pf_add G H).left = [] ↔ G.left = [] ∧ H.left = [] := by
  constructor
  · intro h
    constructor <;> by_contra hne
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
      have : pf_add a H ∈ (pf_add G H).left :=
        pf_add_left_mem.mpr (Or.inl ⟨a, ha, rfl⟩)
      rw [h] at this
      exact List.not_mem_nil this
    · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
      have : pf_add G b ∈ (pf_add G H).left :=
        pf_add_left_mem.mpr (Or.inr ⟨b, hb, rfl⟩)
      rw [h] at this
      exact List.not_mem_nil this
  · rintro ⟨hG, hH⟩
    by_contra hne
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hne
    rcases pf_add_left_mem.mp hg with ⟨a, ha, -⟩ | ⟨b, hb, -⟩
    · rw [hG] at ha; exact List.not_mem_nil ha
    · rw [hH] at hb; exact List.not_mem_nil hb

theorem pf_add_right_eq_nil {G H : Game} :
    (pf_add G H).right = [] ↔ G.right = [] ∧ H.right = [] := by
  constructor
  · intro h
    constructor <;> by_contra hne
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
      have : pf_add a H ∈ (pf_add G H).right :=
        pf_add_right_mem.mpr (Or.inl ⟨a, ha, rfl⟩)
      rw [h] at this
      exact List.not_mem_nil this
    · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
      have : pf_add G b ∈ (pf_add G H).right :=
        pf_add_right_mem.mpr (Or.inr ⟨b, hb, rfl⟩)
      rw [h] at this
      exact List.not_mem_nil this
  · rintro ⟨hG, hH⟩
    by_contra hne
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hne
    rcases pf_add_right_mem.mp hg with ⟨a, ha, -⟩ | ⟨b, hb, -⟩
    · rw [hG] at ha; exact List.not_mem_nil ha
    · rw [hH] at hb; exact List.not_mem_nil hb

/-- `attach.map` 与普通 `map` 一致。 -/
theorem pf_attach_map (f : Game → Game) (l : List Game) :
    l.attach.map (fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact congrArg (f a :: ·) ih

/-- 加零形式不变（字面相等）。 -/
theorem pf_add_zero : ∀ G : Game, pf_add G zero = G := by
  apply Game.induction'
  intro L R ihL ihR
  show pf_add (.mk L R) (.mk [] []) = .mk L R
  rw [pf_add_mk]
  simp only [List.attach_nil, List.map_nil, List.append_nil]
  have eL : L.map (fun g => pf_add g (.mk [] [])) = L :=
    calc L.map (fun g => pf_add g (.mk [] []))
        = L.map (fun g => g) :=
          List.map_congr_left (fun g hg => ihL g hg)
      _ = L := List.map_id' L
  have eR : R.map (fun g => pf_add g (.mk [] [])) = R :=
    calc R.map (fun g => pf_add g (.mk [] []))
        = R.map (fun g => g) :=
          List.map_congr_left (fun g hg => ihR g hg)
      _ = R := List.map_id' R
  rw [pf_attach_map (fun g => pf_add g (.mk [] [])) L,
    pf_attach_map (fun g => pf_add g (.mk [] [])) R, eL, eR]

/-- 零形式加任何形式不变（字面相等）。 -/
theorem pf_zero_add : ∀ G : Game, pf_add zero G = G := by
  apply Game.induction'
  intro L R ihL ihR
  show pf_add (.mk [] []) (.mk L R) = .mk L R
  rw [pf_add_mk]
  simp only [List.attach_nil, List.map_nil, List.nil_append]
  have eL : L.map (pf_add (.mk [] [])) = L :=
    calc L.map (pf_add (.mk [] []))
        = L.map (fun g => g) :=
          List.map_congr_left (fun g hg => ihL g hg)
      _ = L := List.map_id' L
  have eR : R.map (pf_add (.mk [] [])) = R :=
    calc R.map (pf_add (.mk [] []))
        = R.map (fun g => g) :=
          List.map_congr_left (fun g hg => ihR g hg)
      _ = R := List.map_id' R
  rw [pf_attach_map (pf_add (.mk [] [])) L,
    pf_attach_map (pf_add (.mk [] [])) R, eL, eR]

/-- 和的子局面都是子局面的和。 -/
theorem pf_subposition_add_inv {K X : Game}
    (h : Subposition K X) :
    ∀ G H, X = pf_add G H →
      ∃ G' H', Subposition G' G ∧ Subposition H' H ∧
        K = pf_add G' H' := by
  induction h with
  | refl =>
    intro G H hX
    exact ⟨G, H, Subposition.refl _, Subposition.refl _, hX⟩
  | ofOption hopt _ ih =>
    intro G H hX
    subst hX
    rcases hopt with hopt | hopt
    · rcases pf_add_left_mem.mp hopt with
        ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨G', H', hG', hH', rfl⟩ := ih a H rfl
        exact ⟨G', H',
          Subposition.ofOption (Or.inl ha) hG', hH', rfl⟩
      · obtain ⟨G', H', hG', hH', rfl⟩ := ih G b rfl
        exact ⟨G', H', hG',
          Subposition.ofOption (Or.inl hb) hH', rfl⟩
    · rcases pf_add_right_mem.mp hopt with
        ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨G', H', hG', hH', rfl⟩ := ih a H rfl
        exact ⟨G', H',
          Subposition.ofOption (Or.inr ha) hG', hH', rfl⟩
      · obtain ⟨G', H', hG', hH', rfl⟩ := ih G b rfl
        exact ⟨G', H', hG',
          Subposition.ofOption (Or.inr hb) hH', rfl⟩

/-- 非负整数形式：1 的迭代和。 -/
def pf_intPos : ℕ → Game
  | 0 => zero
  | n + 1 => pf_add (pf_intPos n) one

/-- 整数形式：非负为 1 的迭代和，负为其共轭。 -/
def pf_intForm : ℤ → Game
  | Int.ofNat n => pf_intPos n
  | Int.negSucc n => pf_conj (pf_intPos (n + 1))

theorem pf_intForm_one : pf_intForm 1 = one := by
  show pf_intPos 1 = one
  rw [pf_intPos, pf_intPos, pf_zero_add]

theorem pf_intForm_negOne : pf_intForm (-1) = negOne := by
  show pf_conj (pf_intPos 1) = negOne
  rw [pf_intPos, pf_intPos, pf_zero_add, pf_conj_one]

/-- `1` 是每个正整数形式的子局面。 -/
theorem pf_one_subposition_intPos :
    ∀ n : ℕ, Subposition one (pf_intPos (n + 1)) := by
  intro n
  induction n with
  | zero =>
    show Subposition one (pf_add zero one)
    rw [pf_zero_add]
    exact Subposition.refl one
  | succ n ih =>
    apply Subposition.ofOption _ ih
    left
    rw [pf_intPos, pf_add_left_mem]
    exact Or.inr ⟨zero, by simp [one, Game.left],
      by rw [pf_add_zero]⟩

/-! ## Universe 与无整数条件 -/

/-- Universe：含零形式、遗传、且对共轭与加法封闭的
形式集（原文所用性质）。 -/
structure pf_universe where
  carrier : Set Game
  zero_mem : zero ∈ carrier
  hereditary : Hereditary carrier
  conj_mem : ∀ G ∈ carrier, pf_conj G ∈ carrier
  add_mem : ∀ G ∈ carrier, ∀ H ∈ carrier, pf_add G H ∈ carrier

/-- 含 1 的 universe 含全部整数形式：共轭给出负整数，
加法给出正整数的迭代和。 -/
theorem pf_contains_ints_of_one (U : pf_universe)
    (h1 : one ∈ U.carrier) :
    ∀ n : ℤ, pf_intForm n ∈ U.carrier := by
  have hpos : ∀ n : ℕ, pf_intPos n ∈ U.carrier := by
    intro n
    induction n with
    | zero => exact U.zero_mem
    | succ n ih =>
      rw [pf_intPos]
      exact U.add_mem _ ih _ h1
  intro n
  cases n with
  | ofNat n => exact hpos n
  | negSucc n =>
    show pf_conj (pf_intPos (n + 1)) ∈ U.carrier
    exact U.conj_mem _ (hpos (n + 1))

/-- 含 1̄ 的 universe 也含全部整数形式：先由共轭得 1。 -/
theorem pf_contains_ints_of_negOne (U : pf_universe)
    (h1 : negOne ∈ U.carrier) :
    ∀ n : ℤ, pf_intForm n ∈ U.carrier := by
  apply pf_contains_ints_of_one
  have h := U.conj_mem _ h1
  rwa [pf_conj_negOne] at h

/-- 无整数 universe：不含字面 1、1̄（形状意义下，重复
选项等同），也不含任何非零整数形式。 -/
def pf_without_ints (U : pf_universe) : Prop :=
  (∀ G ∈ U.carrier, ¬ OneShape G ∧ ¬ NegOneShape G) ∧
    ∀ n : ℤ, n ≠ 0 → pf_intForm n ∉ U.carrier

/-- 无整数 universe 排除 1 与 1̄，且不含全部整数形式
（否则由上两定理含 1，与排除矛盾）。 -/
theorem pf_without_ints_excludes (U : pf_universe)
    (hU : pf_without_ints U) :
    one ∉ U.carrier ∧ negOne ∉ U.carrier ∧
      ¬ ∀ n : ℤ, pf_intForm n ∈ U.carrier := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact (hU.1 one h).1 oneShape_one
  · intro h
    exact (hU.1 negOne h).2 negOneShape_negOne
  · intro h
    have h1 : pf_intForm 1 ∈ U.carrier := h 1
    rw [pf_intForm_one] at h1
    exact (hU.1 one h1).1 oneShape_one

/-- 无整数 universe 的 pf 只有零形式。 -/
theorem pf_of_universe_eq (U : pf_universe)
    (hU : pf_without_ints U) :
    pf_of U.carrier = {zero} :=
  pf_eq U.hereditary
    (fun G hG => (hU.1 G hG).1)
    (fun G hG => (hU.1 G hG).2)
    U.zero_mem

/-! ## Dicot universe -/

/-- Dicot 形式：每个子局面要么两侧皆空、要么两侧皆
非空。1 与 1̄ 都不是 dicot（一侧有路、另一侧无路）。 -/
def pf_dicot (G : Game) : Prop :=
  ∀ H, Subposition H G → (H.left = [] ↔ H.right = [])

theorem pf_dicot_zero : pf_dicot zero := by
  intro H hH
  rw [eq_zero_of_subposition_zero hH]
  simp [zero, Game.left, Game.right]

theorem pf_not_dicot_one : ¬ pf_dicot one := by
  intro h
  have h1 := h one (Subposition.refl one)
  simp [one, Game.left, Game.right] at h1

theorem pf_not_dicot_negOne : ¬ pf_dicot negOne := by
  intro h
  have h1 := h negOne (Subposition.refl negOne)
  simp [negOne, Game.left, Game.right] at h1

/-- Dicot 形式的选项仍 dicot。 -/
theorem pf_dicot_of_option {g G : Game} (hG : pf_dicot G)
    (hg : g ∈ G.left ∨ g ∈ G.right) : pf_dicot g :=
  fun H hH => hG H (Subposition.ofOption hg hH)

/-- Dicot 形式的子局面仍 dicot。 -/
theorem pf_dicot_of_subposition {H G : Game} (hG : pf_dicot G)
    (h : Subposition H G) : pf_dicot H := by
  induction h with
  | refl => exact hG
  | ofOption hopt _ ih =>
    exact ih (pf_dicot_of_option hG hopt)

/-- Dicot 对共轭封闭。 -/
theorem pf_dicot_conj {G : Game} (hG : pf_dicot G) :
    pf_dicot (pf_conj G) := by
  intro K hK
  obtain ⟨H, hH, rfl⟩ := pf_subposition_conj_inv hK G rfl
  rw [pf_conj_left, pf_conj_right]
  have h := hG H hH
  constructor
  · intro hnil
    have : H.right = [] := by
      by_contra hne
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
      have : pf_conj a ∈ H.right.map pf_conj :=
        List.mem_map.mpr ⟨a, ha, rfl⟩
      rw [hnil] at this
      exact List.not_mem_nil this
    rw [h.mpr this]
    rfl
  · intro hnil
    have : H.left = [] := by
      by_contra hne
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
      have : pf_conj a ∈ H.left.map pf_conj :=
        List.mem_map.mpr ⟨a, ha, rfl⟩
      rw [hnil] at this
      exact List.not_mem_nil this
    rw [h.mp this]
    rfl

/-- Dicot 对加法封闭：和的子局面是子局面的和，两侧
是否为空由两分量决定。 -/
theorem pf_dicot_add {G H : Game} (hG : pf_dicot G)
    (hH : pf_dicot H) : pf_dicot (pf_add G H) := by
  intro K hK
  obtain ⟨G', H', hG', hH', rfl⟩ :=
    pf_subposition_add_inv hK G H rfl
  rw [pf_add_left_eq_nil, pf_add_right_eq_nil]
  have h1 := hG G' hG'
  have h2 := hH H' hH'
  constructor
  · rintro ⟨hGl, hHl⟩
    exact ⟨h1.mp hGl, h2.mp hHl⟩
  · rintro ⟨hGr, hHr⟩
    exact ⟨h1.mpr hGr, h2.mpr hHr⟩

/-- Dicot 形式构成 universe。 -/
def pf_dicot_universe : pf_universe where
  carrier := {G | pf_dicot G}
  zero_mem := pf_dicot_zero
  hereditary := fun _ hG _ hg => pf_dicot_of_option hG hg
  conj_mem := fun _ hG => pf_dicot_conj hG
  add_mem := fun _ hG _ hH => pf_dicot_add hG hH

/-- Dicot universe 无整数：1、1̄ 形状一侧空一侧非空，
与 dicot 矛盾；非零整数形式有 1 或 1̄ 为子局面，
子局面 dicot 而 1、1̄ 不 dicot，矛盾。 -/
theorem pf_dicot_without_ints :
    pf_without_ints pf_dicot_universe := by
  constructor
  · intro G hG
    constructor
    · rintro ⟨hL, -, hR⟩
      exact hL ((hG G (Subposition.refl G)).mpr hR)
    · rintro ⟨hL, hR, -⟩
      exact hR ((hG G (Subposition.refl G)).mp hL)
  · intro n hn hmem
    cases n with
    | ofNat n =>
      cases n with
      | zero => exact hn rfl
      | succ n =>
        have hsub := pf_one_subposition_intPos n
        have hdicot : pf_dicot (pf_intPos (n + 1)) := hmem
        exact pf_not_dicot_one
          (pf_dicot_of_subposition hdicot hsub)
    | negSucc n =>
      have hdicot : pf_dicot (pf_conj (pf_intPos (n + 1))) :=
        hmem
      have hsub : Subposition negOne
          (pf_conj (pf_intPos (n + 1))) := by
        have h := pf_subposition_conj (pf_one_subposition_intPos n)
        rwa [pf_conj_one] at h
      exact pf_not_dicot_negOne
        (pf_dicot_of_subposition hdicot hsub)

/-- Dicot universe 的 pf 只有零形式。 -/
theorem pf_of_dicot :
    pf_of pf_dicot_universe.carrier = {zero} :=
  pf_of_universe_eq _ pf_dicot_without_ints

/-! ## 递归比较判定 -/

/-- 结局偏序（左的视角）：ℒ 最大、ℛ 最小，𝒩 与 𝒫
居中不可比。`pf_outcome_le a b = true` 即 `a ≤ b`。 -/
def pf_outcome_le : Outcome → Outcome → Bool
  | .R, _ => true
  | _, .L => true
  | .N, .N => true
  | .P, .P => true
  | _, _ => false

theorem pf_outcome_le_refl (o : Outcome) :
    pf_outcome_le o o = true := by
  cases o <;> rfl

/-- 模测试集 `S` 的比较：`G ≥_S H` 当且仅当对每个
`X ∈ S`，`o(G+X) ≥ o(H+X)`（结局偏序）。 -/
def pf_ge (S : Set Game) (G H : Game) : Prop :=
  ∀ X ∈ S, pf_outcome_le (pf_outcome (pf_add H X))
    (pf_outcome (pf_add G X)) = true

/-- `G, H ∈ pf(U)` 时二者都是零形式，故 `G ≥_{pf(U)} H`：
原文所求的递归比较测试，平凡地成立。 -/
theorem pf_ge_of_mem_pf (U : pf_universe)
    (hU : pf_without_ints U) {G H : Game}
    (hG : G ∈ pf_of U.carrier) (hH : H ∈ pf_of U.carrier) :
    pf_ge (pf_of U.carrier) G H := by
  rw [pf_of_universe_eq U hU] at hG hH
  simp only [Set.mem_singleton_iff] at hG hH
  intro X hX
  rw [pf_of_universe_eq U hU] at hX
  simp only [Set.mem_singleton_iff] at hX
  rw [hG, hH, hX]
  exact pf_outcome_le_refl _

/-- 字面零测试。 -/
def pf_isZero (G : Game) : Bool :=
  G.left.isEmpty && G.right.isEmpty

theorem pf_isZero_iff {G : Game} :
    pf_isZero G = true ↔ G = zero := by
  constructor
  · intro h
    apply eq_zero_of_not_nonzero
    simp only [pf_isZero, Bool.and_eq_true, List.isEmpty_iff] at h
    simp [Nonzero, h.1, h.2]
  · intro h
    rw [h]
    rfl

/-- pf(U) 成员判定就是字面零测试。 -/
theorem pf_mem_pf_iff (U : pf_universe)
    (hU : pf_without_ints U) {G : Game} :
    G ∈ pf_of U.carrier ↔ pf_isZero G = true := by
  rw [pf_of_universe_eq U hU]
  simp [pf_isZero_iff]

/-- 模 pf(U) 比较任意短形式：唯一测试加数是零，故等价于
递归计算两边 misère 结局（`pf_outcome` 为结构递归）后
在结局偏序中比较。 -/
theorem pf_ge_iff_outcome_le (U : pf_universe)
    (hU : pf_without_ints U) (G H : Game) :
    pf_ge (pf_of U.carrier) G H ↔
      pf_outcome_le (pf_outcome H) (pf_outcome G) = true := by
  constructor
  · intro h
    have h0 : zero ∈ pf_of U.carrier := by
      rw [pf_of_universe_eq U hU]
      exact rfl
    have := h zero h0
    rwa [pf_add_zero, pf_add_zero] at this
  · intro h X hX
    rw [pf_of_universe_eq U hU] at hX
    simp only [Set.mem_singleton_iff] at hX
    rw [hX, pf_add_zero, pf_add_zero]
    exact h

/-- 上述比较可判定。 -/
def pf_ge_decidable (U : pf_universe)
    (hU : pf_without_ints U) (G H : Game) :
    Decidable (pf_ge (pf_of U.carrier) G H) :=
  decidable_of_iff _ (pf_ge_iff_outcome_le U hU G H).symm

end PFreeMisere
