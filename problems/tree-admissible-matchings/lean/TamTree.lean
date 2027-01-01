/-
整题补齐：`problems/tree-admissible-matchings/paper/TreeAdmissibleDP.md`
（k-admissible matchings of trees 的三状态 DP）。

本文件（TamTree）：有根树、匹配选择、三状态 DP 数组与 max-plus 卷积的定义。
已有 §1 分划消去引理在仓库 `adjacent-math/tree-admissible-matchings/lean/
AdmissibleMatching.lean`（`TreeAdmissible.admissible_iff`：非空匹配
k-admissible ⟺ 冲突边数 c_T(M) ≤ k-1），本补齐以该刻画为出发点形式化
§2 DP 正确性、§3 截断卷积复杂度、§4 路径闭式、§5 正则性恒等式的应用
（§5 恒等式为 Crupi–Ficarra–Lax 引用定理，作具名假设，见 TamMain）。

编码说明：
* 有根树 `RTree.node cs`，cs 为子节点列表；原文对任意有限树任选根，
  DP 只依赖有根结构。
* 选择 `Sel t`：每个子节点处递归选择，外加至多一条选中的父子边
  （`PSel` 的 `here` 标记）；`valid` 即匹配约束（选中边时子节点不再
  与其子节点匹配，且至多一条选中边）。分数 = 选中边数；冲突数按原文
  c_T 的局部化：未选边两端都已匹配时计 1，边界由父边是否选中
  （`parent` 标记）与本节点是否与子节点匹配决定。
* 三状态 U/P/C 与原文一致：U 根未匹配，P 根与父匹配（边不在子树内
  计分），C 根与恰一个子节点匹配。数组下标为精确冲突预算 b，
  不可行记 ⊥（WithBot ℕ）。
* DP 按子节点列表递归合并，合并公式即原文 (2)（已处理部分为尾部
  子节点列表，公式形式相同）。
-/
import Mathlib.Tactic

namespace Tam

/-- 有根树：节点带子节点列表。 -/
inductive RTree where
  | node (cs : List RTree)

/-- 顶点数。 -/
def size : RTree → ℕ
  | .node cs => 1 + (cs.map size).sum
termination_by t => sizeOf t
decreasing_by
  simp_wf
  exact lt_of_lt_of_le (List.sizeOf_lt_of_mem ‹_›) (Nat.le_add_left _ _)

theorem size_pos (t : RTree) : 0 < size t := by
  cases t with
  | node cs =>
    have h : size (RTree.node cs) = 1 + (cs.map size).sum := by rw [size]
    omega

-- 子树上的匹配选择（互归纳）：`Sel` 为单棵树的选择，
-- `PSel` 为一列子节点的选择，`here` 表示父子边被选中。
-- （互归纳类型，doc 注释不能直接置于 mutual 前）
mutual
inductive Sel : RTree → Type
  | node {cs : List RTree} (p : PSel cs) : Sel (.node cs)
inductive PSel : List RTree → Type
  | nil : PSel []
  | cons {w : RTree} {cs : List RTree} (sel : Sel w) (rest : PSel cs)
      (here : Bool) : PSel (w :: cs)
end

/-- 子节点列表中是否有选中边（即根是否与某个子节点匹配）。 -/
def PSel.hasSel : {cs : List RTree} → PSel cs → Bool
  | _, .nil => false
  | _, .cons _ rest here => here || rest.hasSel

/-- 根是否与某个子节点匹配。 -/
def Sel.childMatched : {t : RTree} → Sel t → Bool
  | _, .node p => p.hasSel

-- 选择的分数：选中边数。
mutual
def score : {t : RTree} → Sel t → ℕ
  | _, .node p => pscore p
def pscore : {cs : List RTree} → PSel cs → ℕ
  | _, .nil => 0
  | _, .cons sel rest here => score sel + pscore rest + here.toNat
end

-- 匹配约束：选中父子边时子节点不与其子节点匹配，且至多一条选中边。
mutual
def valid : {t : RTree} → Sel t → Prop
  | _, .node p => pvalid p
def pvalid : {cs : List RTree} → PSel cs → Prop
  | _, .nil => True
  | _, .cons sel rest here =>
      valid sel ∧ pvalid rest ∧ (here = true →
        sel.childMatched = false ∧ rest.hasSel = false)
end

-- 冲突数：`parent` 表示根已与父匹配。未选边两端都已匹配时计 1：
-- 子节点边未选、根已匹配（与父或与某个子节点）、且子节点与
-- 其子节点匹配时，该边为冲突边。
-- （互递归定义）
mutual
def conflict (parent : Bool) : {t : RTree} → Sel t → ℕ
  | _, .node p => pconflict (parent || p.hasSel) p
def pconflict (μ : Bool) : {cs : List RTree} → PSel cs → ℕ
  | _, .nil => 0
  | _, .cons sel rest here =>
      (if μ && !here && sel.childMatched then 1 else 0)
        + conflict here sel + pconflict μ rest
end

/-- 三状态：U 根未匹配，P 根与父匹配，C 根与一个子节点匹配。 -/
inductive St where
  | U | P | C
deriving DecidableEq

/-- 状态的父匹配标记。 -/
def St.parent : St → Bool
  | .U => false
  | .P => true
  | .C => false

/-- 部分选择与状态相容：U/P 无选中边，C 有选中边。 -/
def pstateOK (s : St) {cs : List RTree} (p : PSel cs) : Prop :=
  match s with
  | .U => p.hasSel = false
  | .P => p.hasSel = false
  | .C => p.hasSel = true

/-- 部分选择的边界标记 μ：根已匹配（与父或与子节点）。 -/
def St.μ : St → Bool
  | .U => false
  | .P => true
  | .C => true

/-- DP 数组：精确冲突预算 ↦ 最大分数（⊥ 为不可行）。 -/
def Arr := ℕ → WithBot ℕ

/-- 三状态数组。 -/
def Arrs := St → Arr

/-- 数组逐点取 max。 -/
def amax (A B : Arr) : Arr := fun b => max (A b) (B b)

/-- 分数整体加一（选中一条边的收益）。 -/
def add1 (A : Arr) : Arr := fun b => A b + 1

/-- 带预算平移 s 的 max-plus 卷积（原文 ⊗_s）。 -/
def conv (s : ℕ) (A B : Arr) : Arr :=
  fun b => (Finset.range (b + 1)).sup
    (fun i => if s + i ≤ b then A i + B (b - s - i) else ⊥)

/-- 卷积下界：任一分解给出下界。 -/
theorem le_conv {s b i j : ℕ} (h : i + j + s = b) (A B : Arr) :
    A i + B j ≤ conv s A B b := by
  unfold conv
  refine le_trans ?_ (Finset.le_sup (b := i) (f := fun i =>
    if s + i ≤ b then A i + B (b - s - i) else ⊥)
    (Finset.mem_range.mpr (by omega)))
  rw [if_pos (by omega)]
  have hidx : b - s - i = j := by omega
  rw [hidx]

/-- 卷积取到有限值时有达到它的分解。 -/
theorem conv_eq_coe {s b m : ℕ} {A B : Arr} (h : conv s A B b = m) :
    ∃ i j x y : ℕ, i + j + s = b ∧ A i = x ∧ B j = y ∧ x + y = m := by
  obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (b + 1))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ b)⟩
    (fun i => if s + i ≤ b then A i + B (b - s - i) else ⊥)
  rw [Finset.mem_range] at hi
  have hterm : (if s + i ≤ b then A i + B (b - s - i) else ⊥) = m := by
    rw [← hsup]; exact h
  by_cases hle : s + i ≤ b
  · rw [if_pos hle] at hterm
    cases hA : A i with
    | bot => simp [hA] at hterm
    | coe x =>
      cases hB : B (b - s - i) with
      | bot => simp [hB] at hterm
      | coe y =>
        refine ⟨i, b - s - i, x, y, by omega, hA, hB, ?_⟩
        rw [hA, hB] at hterm
        rw [← WithBot.coe_add] at hterm
        exact WithBot.coe_eq_coe.mp hterm
  · rw [if_neg hle] at hterm
    exact absurd hterm (by simp)

/-- max 取到有限值时某一支达到。 -/
theorem amax_eq_coe {A B : Arr} {b m : ℕ} (h : amax A B b = m) :
    A b = m ∨ B b = m := by
  unfold amax at h
  rcases le_total (A b) (B b) with hle | hle
  · exact Or.inr (by rwa [max_eq_right hle] at h)
  · exact Or.inl (by rwa [max_eq_left hle] at h)

theorem le_amax_left (A B : Arr) (b : ℕ) : A b ≤ amax A B b :=
  le_max_left _ _

theorem le_amax_right (A B : Arr) (b : ℕ) : B b ≤ amax A B b :=
  le_max_right _ _

/-- 初始数组：无子节点时 U/P 在预算 0 分数 0，C 不可行。 -/
def init : Arrs := fun s b => if b = 0 ∧ s ≠ St.C then 0 else ⊥

/-- 原文合并公式 (2)：把子节点 w 的完成数组 `child` 并入
已处理子节点的部分数组 `tail`。 -/
def merge (child tail : Arrs) : Arrs := fun s =>
  match s with
  | .U => amax (conv 0 (tail .U) (child .U)) (conv 0 (tail .U) (child .C))
  | .P => amax (conv 0 (tail .P) (child .U)) (conv 1 (tail .P) (child .C))
  | .C => amax (amax (conv 0 (tail .C) (child .U))
      (conv 1 (tail .C) (child .C)))
      (add1 (conv 0 (tail .P) (child .P)))

-- 单棵树的三状态 DP 数组与子节点列表的部分 DP 数组（互递归）。
mutual
def dp : RTree → Arrs
  | .node cs => dpChildren cs
def dpChildren : List RTree → Arrs
  | [] => init
  | w :: cs => merge (dp w) (dpChildren cs)
end

end Tam
