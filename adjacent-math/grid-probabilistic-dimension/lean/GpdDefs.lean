/-
  网格概率度量维数（GridProbabilisticDimension.md）共享定义。
  棋盘顶点 Fin a × Fin b（坐标 0 起）；边以中点坐标表示，
  顶点到边距离 = 到中点曼哈顿距离 - 1/2（原文 Proof I）。
  多项式 E/I/H/R/R_m 按原文公式 (1)(2) 定义于 ℤ[X]；
  I 的有限和用卷积幂 powConv 展开（每因子维数 ≥1，
  恰为原文对组分求和）。pdim 按原文式 (3) 的计数形式定义
  （期望恒等式为 Geneson–Lu–Worley 定理 3.1，原文引用）。
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

open Finset Polynomial

namespace Gpd

/-- 棋盘顶点。 -/
abbrev Vtx (a b : ℕ) := Fin a × Fin b

/-- 有理坐标点曼哈顿距离。 -/
def mdist (u v : ℚ × ℚ) : ℚ := |u.1 - v.1| + |u.2 - v.2|

/-- 顶点坐标（有理数）。 -/
def vcoord {a b : ℕ} (w : Vtx a b) : ℚ × ℚ := (w.1.val, w.2.val)

/-- 网格边：横边（左端点坐标）与竖边（下端点坐标）。 -/
inductive Edge (a b : ℕ) where
  | horiz : Fin (a - 1) → Fin b → Edge a b
  | vert : Fin a → Fin (b - 1) → Edge a b
deriving DecidableEq

/-- 边与两类边参数的和类型等价。 -/
def edgeEquiv {a b : ℕ} : Edge a b ≃ (Fin (a - 1) × Fin b) ⊕ (Fin a × Fin (b - 1)) where
  toFun
    | Edge.horiz i j => Sum.inl (i, j)
    | Edge.vert i j => Sum.inr (i, j)
  invFun
    | Sum.inl p => Edge.horiz p.1 p.2
    | Sum.inr p => Edge.vert p.1 p.2
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

instance {a b : ℕ} : Fintype (Edge a b) := Fintype.ofEquiv _ edgeEquiv.symm

/-- 边中点坐标。 -/
def mid {a b : ℕ} : Edge a b → ℚ × ℚ
  | Edge.horiz i j => ((i.val : ℚ) + 1 / 2, j.val)
  | Edge.vert i j => (i.val, (j.val : ℚ) + 1 / 2)

/-- 顶点到边距离（到中点距离减 1/2）。 -/
def edist {a b : ℕ} (w : Vtx a b) (e : Edge a b) : ℚ :=
  mdist (vcoord w) (mid e) - 1 / 2

/-- 顶点分辨集。 -/
def vRes {a b : ℕ} (S : Finset (Vtx a b)) : Prop :=
  ∀ u v : Vtx a b, u ≠ v → ∃ w ∈ S, mdist (vcoord w) (vcoord u) ≠ mdist (vcoord w) (vcoord v)

/-- 边分辨集。 -/
def eRes {a b : ℕ} (S : Finset (Vtx a b)) : Prop :=
  ∀ e₁ e₂ : Edge a b, e₁ ≠ e₂ → ∃ w ∈ S, edist w e₁ ≠ edist w e₂

/-- 混合对象到地标的距离。 -/
def odist {a b : ℕ} (w : Vtx a b) : Vtx a b ⊕ Edge a b → ℚ
  | Sum.inl u => mdist (vcoord w) (vcoord u)
  | Sum.inr e => edist w e

/-- 混合分辨集。 -/
def mRes {a b : ℕ} (S : Finset (Vtx a b)) : Prop :=
  ∀ o₁ o₂ : Vtx a b ⊕ Edge a b, o₁ ≠ o₂ → ∃ w ∈ S, odist w o₁ ≠ odist w o₂

/-- 横轴跨越：触及左右两边。 -/
def spansX {a b : ℕ} (S : Finset (Vtx a b)) : Prop :=
  (∃ w ∈ S, w.1.val = 0) ∧ ∃ w ∈ S, w.1.val = a - 1

/-- 纵轴跨越：触及上下两边。 -/
def spansY {a b : ℕ} (S : Finset (Vtx a b)) : Prop :=
  (∃ w ∈ S, w.2.val = 0) ∧ ∃ w ∈ S, w.2.val = b - 1

/-- 含于一条内部竖线。 -/
def lineX {a b : ℕ} (S : Finset (Vtx a b)) : Prop :=
  ∃ c : ℕ, 0 < c ∧ c < a - 1 ∧ ∀ w ∈ S, w.1.val = c

/-- 含于一条内部横线。 -/
def lineY {a b : ℕ} (S : Finset (Vtx a b)) : Prop :=
  ∃ c : ℕ, 0 < c ∧ c < b - 1 ∧ ∀ w ∈ S, w.2.val = c

/-- 含于内部线（竖或横）。 -/
def lineCont {a b : ℕ} (S : Finset (Vtx a b)) : Prop := lineX S ∨ lineY S

/-- 含于 D1 型对角并 {x≤c,y>d}∪{x>c,y≤d}。 -/
def diag1 {a b : ℕ} (S : Finset (Vtx a b)) : Prop :=
  ∃ c d : ℕ, c < a - 1 ∧ d < b - 1 ∧
    ∀ w ∈ S, (w.1.val ≤ c ∧ d < w.2.val) ∨ (c < w.1.val ∧ w.2.val ≤ d)

/-- 含于 D2 型对角并 {x≤c,y≤d}∪{x>c,y>d}。 -/
def diag2 {a b : ℕ} (S : Finset (Vtx a b)) : Prop :=
  ∃ c d : ℕ, c < a - 1 ∧ d < b - 1 ∧
    ∀ w ∈ S, (w.1.val ≤ c ∧ w.2.val ≤ d) ∨ (c < w.1.val ∧ d < w.2.val)

/-- 同序对角障碍：含于 D2 且两块均非空（矩阵同序切）。 -/
def sameDiag {a b : ℕ} (S : Finset (Vtx a b)) : Prop :=
  ∃ c d : ℕ, c < a - 1 ∧ d < b - 1 ∧
    (∀ w ∈ S, (w.1.val ≤ c ∧ w.2.val ≤ d) ∨ (c < w.1.val ∧ d < w.2.val)) ∧
    (∃ w ∈ S, w.1.val ≤ c ∧ w.2.val ≤ d) ∧ ∃ w ∈ S, c < w.1.val ∧ d < w.2.val

/-- 逆序对角障碍：含于 D1 且两块均非空（矩阵逆序切）。 -/
def revDiag {a b : ℕ} (S : Finset (Vtx a b)) : Prop :=
  ∃ c d : ℕ, c < a - 1 ∧ d < b - 1 ∧
    (∀ w ∈ S, (w.1.val ≤ c ∧ d < w.2.val) ∨ (c < w.1.val ∧ w.2.val ≤ d)) ∧
    (∃ w ∈ S, w.1.val ≤ c ∧ d < w.2.val) ∧ ∃ w ∈ S, c < w.1.val ∧ w.2.val ≤ d

/-! ## 二进制矩阵 -/

/-- 无空行空列。 -/
def noEmpty {r s : ℕ} (M : Finset (Fin r × Fin s)) : Prop :=
  (∀ i, ∃ j, (i, j) ∈ M) ∧ ∀ j, ∃ i, (i, j) ∈ M

/-- 同序切（直和分解）。 -/
def sameCut {r s : ℕ} (M : Finset (Fin r × Fin s)) : Prop :=
  ∃ r₁ s₁ : ℕ, 0 < r₁ ∧ r₁ < r ∧ 0 < s₁ ∧ s₁ < s ∧
    ∀ p ∈ M, (p.1.val < r₁ ∧ p.2.val < s₁) ∨ (r₁ ≤ p.1.val ∧ s₁ ≤ p.2.val)

/-- 逆序切。 -/
def revCut {r s : ℕ} (M : Finset (Fin r × Fin s)) : Prop :=
  ∃ r₁ s₁ : ℕ, 0 < r₁ ∧ r₁ < r ∧ 0 < s₁ ∧ s₁ < s ∧
    ∀ p ∈ M, (p.1.val < r₁ ∧ s₁ ≤ p.2.val) ∨ (r₁ ≤ p.1.val ∧ p.2.val < s₁)

/-- 直和不可分解（无空行列且无同序切）。 -/
def indecomp {r s : ℕ} (M : Finset (Fin r × Fin s)) : Prop :=
  noEmpty M ∧ ¬ sameCut M

/-- 集合族的生成多项式 ∑ X^|S|。 -/
noncomputable def genPoly {α : Type*} [DecidableEq α] (F : Finset (Finset α)) :
    Polynomial ℤ :=
  ∑ S ∈ F, X ^ S.card

/-! ## 原文多项式 -/

/-- E_{r,s}(z)（原文定义）。 -/
noncomputable def Epoly (r s : ℕ) : Polynomial ℤ :=
  ∑ u ∈ range (r + 1), ∑ v ∈ range (s + 1),
    C ((-1 : ℤ) ^ (r - u + (s - v)) * (Nat.choose r u * Nat.choose s v : ℤ)) *
      (1 + X) ^ (u * v)

/-- E 在零维数处截断为 0（卷积用）。 -/
noncomputable def Epos (r s : ℕ) : Polynomial ℤ :=
  if r = 0 ∨ s = 0 then 0 else Epoly r s

/-- 二元卷积。 -/
noncomputable def convFull (f g : ℕ → ℕ → Polynomial ℤ) (r s : ℕ) : Polynomial ℤ :=
  ∑ r₁ ∈ range (r + 1), ∑ s₁ ∈ range (s + 1), f r₁ s₁ * g (r - r₁) (s - s₁)

/-- Epos 的 k 重卷积幂（展开即原文组分求和）。 -/
noncomputable def powConv : ℕ → ℕ → ℕ → Polynomial ℤ
  | 0, r, s => if r = 0 ∧ s = 0 then 1 else 0
  | k + 1, r, s => convFull (powConv k) Epos r s

/-- I_{r,s}(z)（原文有限和）。 -/
noncomputable def Ipoly (r s : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Icc 1 (min r s), (-1 : Polynomial ℤ) ^ (k - 1) * powConv k r s

/-- H_{r,s} = 2I - E。 -/
noncomputable def Hpoly (r s : ℕ) : Polynomial ℤ := 2 * Ipoly r s - Epoly r s

/-- 跨越支撑计数 S_a(r)=C(a-2,r-2)（r<2 时为 0，原文越界二项式为零）。 -/
def spanCnt (a r : ℕ) : ℕ := if 2 ≤ r then Nat.choose (a - 2) (r - 2) else 0

/-- 式 (1) 的 R(z)。 -/
noncomputable def Rpoly (a b : ℕ) : Polynomial ℤ :=
  (∑ r ∈ Icc 1 a, ∑ s ∈ Icc 1 b,
    C ((spanCnt a r * Nat.choose b s +
        Nat.choose a r * spanCnt b s : ℤ) -
        spanCnt a r * spanCnt b s) * Hpoly r s)
  - C ((a : ℤ) - 2) * (X ^ 2 * (1 + X) ^ (b - 2))
  - C ((b : ℤ) - 2) * (X ^ 2 * (1 + X) ^ (a - 2))

/-- 式 (2) 的 R_m(z)。 -/
noncomputable def Rmpoly (a b : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Icc 1 a, ∑ s ∈ Icc 1 b,
    C (spanCnt a r * spanCnt b s : ℤ) * Hpoly r s

/-- 式 (3) 的 L_n(P)。 -/
noncomputable def Lpoly (n : ℕ) (P : Polynomial ℤ) : ℚ :=
  ∑ j ∈ range n, (n : ℚ) / (n - j) *
    (1 - (P.coeff j : ℚ) / Nat.choose n j)

/-- 大小为 j 的满足 P 的子集数。 -/
noncomputable def resCount {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset α → Prop) (j : ℕ) : ℕ := by
  classical
  exact (univ.filter fun S : Finset α => P S ∧ S.card = j).card

/-- 式 (3) 计数形式的概率维数。 -/
noncomputable def pdimOf (cnt : ℕ → ℕ) (n : ℕ) : ℚ :=
  ∑ j ∈ range n, (n : ℚ) / (n - j) * (1 - (cnt j : ℚ) / Nat.choose n j)

/-- 顶点概率维数（计数形式）。 -/
noncomputable def pdimV (a b : ℕ) : ℚ := pdimOf (resCount (vRes (a := a) (b := b))) (a * b)

/-- 边概率维数（计数形式）。 -/
noncomputable def pdimE (a b : ℕ) : ℚ := pdimOf (resCount (eRes (a := a) (b := b))) (a * b)

/-- 混合概率维数（计数形式）。 -/
noncomputable def pdimM (a b : ℕ) : ℚ := pdimOf (resCount (mRes (a := a) (b := b))) (a * b)

/-! ## 退化棋盘：路径 -/

/-- 路径顶点分辨。 -/
def pvRes {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ u v : Fin n, u ≠ v → ∃ w ∈ S,
    |(w.val : ℚ) - u.val| ≠ |(w.val : ℚ) - v.val|

/-- 路径边分辨（边中点 i+1/2，距离减 1/2 不影响比较）。 -/
def peRes {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ i j : Fin (n - 1), i ≠ j → ∃ w ∈ S,
    |(w.val : ℚ) - (i.val + 1 / 2)| ≠ |(w.val : ℚ) - (j.val + 1 / 2)|

/-- 路径混合分辨。 -/
def pmRes {n : ℕ} (S : Finset (Fin n)) : Prop :=
  (∀ u v : Fin n, u ≠ v → ∃ w ∈ S, |(w.val : ℚ) - u.val| ≠ |(w.val : ℚ) - v.val|) ∧
  (∀ i j : Fin (n - 1), i ≠ j → ∃ w ∈ S,
    |(w.val : ℚ) - (i.val + 1 / 2)| ≠ |(w.val : ℚ) - (j.val + 1 / 2)|) ∧
  ∀ (u : Fin n) (i : Fin (n - 1)), ∃ w ∈ S,
    |(w.val : ℚ) - u.val| ≠ |(w.val : ℚ) - (i.val + 1 / 2)| - 1 / 2

noncomputable def pdimPV (n : ℕ) : ℚ := pdimOf (resCount (pvRes (n := n))) n
noncomputable def pdimPE (n : ℕ) : ℚ := pdimOf (resCount (peRes (n := n))) n
noncomputable def pdimPM (n : ℕ) : ℚ := pdimOf (resCount (pmRes (n := n))) n

end Gpd
