import McNec
import McThm2

/-!
# 条件耦合可测性：定理 1 组装

原文：problems/measurable-conditioning/paper/ConditioningVariationCharacterization.md

覆盖范围（诚实标注）：
- 定理 1 完整：C_G Borel 可测 ⟺ v_G Borel 可测；普遍可测版本同理。
  测度空间取 Giry 求值 σ-代数（原文：弱拓扑 Borel σ-代数由求值生成）；
  C_G 以矩形公式刻画（原文的耦合运算由该公式定义）；
  X 假设可数生成（原文紧可度量化空间满足）且非空。
- 定理 2 必要性：C_G Borel ⇒ R_G Borel（v_G 零集）。
- 未形式化：定理 2 充分性（依赖 Arsenin–Kunugui Borel 投影定理，Mathlib 没有）、
  命题 3（依赖 Lusin–Novikov 可数截面枚举定理，Mathlib 没有）。
-/

open MeasureTheory Set

namespace Mc

variable {X : Type*} (G : MeasurableSpace X) [mX : MeasurableSpace X]

/-- 定理 1（Borel 版）：C_G Borel 可测 ⟺ v_G Borel 可测。 -/
theorem theorem1_borel (hG : G ≤ mX)
    {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    (hmX : mX = MeasurableSpace.generateFrom (Set.range B)) [Nonempty X]
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)}
    (hC : ∀ (P : ProbabilityMeasure X) (A B' : Set X),
      MeasurableSet[mX] A → MeasurableSet[mX] B' →
      ((C P).toMeasure (A ×ˢ B')).toReal = mcCoup G P.toMeasure A B') :
    Measurable C ↔ Measurable fun p : McM X × McM X => mcV G p.1.1 p.2.1 :=
  ⟨fun h => measurable_mcV_of_measurable_coup G hG hB hmX h hC,
   fun h => measurable_coup_of_measurable_mcV G hG h hC⟩

/-- 定理 1（普遍可测版）：C_G 普遍可测 ⟺ v_G 普遍可测。 -/
theorem theorem1_univ (hG : G ≤ mX)
    {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    (hmX : mX = MeasurableSpace.generateFrom (Set.range B)) [Nonempty X]
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)}
    (hC : ∀ (P : ProbabilityMeasure X) (A B' : Set X),
      MeasurableSet[mX] A → MeasurableSet[mX] B' →
      ((C P).toMeasure (A ×ˢ B')).toReal = mcCoup G P.toMeasure A B') :
    UnivMeas C ↔ UnivMeas fun p : McM X × McM X => mcV G p.1.1 p.2.1 :=
  ⟨fun h => univMeas_mcV_of_univMeas_coup G hG hB hmX h hC,
   fun h => univMeas_coup_of_univMeas_mcV G hG h hC⟩

/-- 定理 2 必要性：C_G Borel ⇒ R_G Borel。 -/
theorem theorem2_necessary (hG : G ≤ mX)
    {B : ℕ → Set X} (hB : ∀ i, MeasurableSet[mX] (B i))
    (hmX : mX = MeasurableSpace.generateFrom (Set.range B)) [Nonempty X]
    {C : ProbabilityMeasure X → ProbabilityMeasure (X × X)} (hCmeas : Measurable C)
    (hC : ∀ (P : ProbabilityMeasure X) (A B' : Set X),
      MeasurableSet[mX] A → MeasurableSet[mX] B' →
      ((C P).toMeasure (A ×ˢ B')).toReal = mcCoup G P.toMeasure A B') :
    MeasurableSet {p : ProbabilityMeasure X × ProbabilityMeasure X |
      ∀ H : Set X, MeasurableSet[G] H → p.1.toMeasure H = p.2.toMeasure H} :=
  measurableSet_RG G hG (measurable_mcV_of_measurable_coup G hG hB hmX hCmeas hC)

end Mc
