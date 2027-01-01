/-
§2 精确判据与 §3 普适阈值的陈述层。
原文：problems/rank-one-borel-polychromatic-shapes/PaperProof.md。
-/
import RbCore
import DeBruijnCorrespondence

namespace Rb

open RankOnePolychromatic

/-- 作用上的多色染色：每条轨道上每个 T 平移都见全部 k 色。 -/
def PolyColoring {X : Type*} [MeasurableSpace X] (A : Action X)
    (T : Finset ℤ) (k : ℕ) (c : X → Fin k) : Prop :=
  (∀ col, MeasurableSet (c ⁻¹' {col})) ∧
    ∀ x, ∀ col : Fin k, ∃ t ∈ T, c ((A.S ^ t) x) = col

/-- 按周期集分划：X 分成有限片 X_p（p ∈ P），每片 p-循环。
允许空片。 -/
def PeriodPartition {X V : Type*} [MeasurableSpace X] [Fintype V] [DecidableEq V]
    (A : Action X) (E : V → V → Prop) : Prop :=
  ∃ Y : ℕ → Set X,
    (∀ p ∈ periods E, PCyclic A p (Y p)) ∧
    (∀ p q, p ∈ periods E → q ∈ periods E → p ≠ q → Disjoint (Y p) (Y q)) ∧
    (∀ x, ∃ p ∈ periods E, x ∈ Y p)

/-- §2 定理（一般有限有向图版）：非空自由 Borel ℤ-作用到有限有向图
的 Borel 同态存在 ⟺ 按周期分划。证明在 RbNecessity/RbSufficiency，
组装在 RbMain。 -/
def CriterionStatement : Prop :=
  ∀ {X V : Type*} [MeasurableSpace X] [Fintype V] [DecidableEq V] [Nonempty X]
    (A : Action X) (E : V → V → Prop),
    (∃ h, Hom A E h) ↔ PeriodPartition A E

/-- 普适阈值 b(T)：被每个自由 Borel ℤ-作用容许的最大 k。
以 1 ∈ P(T,k) 的有限判据定义（§3 定理证明两者相等）；
L 为形状最大值，k 只需查到 |T|。 -/
noncomputable def bThreshold (T : Finset ℤ) (L : ℕ) : ℕ :=
  Nat.findGreatest (fun k => 1 ∈ periods (Edge T L k)) T.card

end Rb
