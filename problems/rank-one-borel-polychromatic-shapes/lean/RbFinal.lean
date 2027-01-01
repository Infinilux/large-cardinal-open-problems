/-
整题覆盖（PaperProof.md §1–§4 全部结论）：
§1 de Bruijn 对应 DeBruijnCorrespondence；§2 精确判据 RbNecessity+
RbSufficiency（周期理论 RbPeriod、marker 引理 RbMarker）组装于
RbMain.rb_criterion/rb_fixed_criterion；§3 普适阈值 b(T)=max{k:1∈P(T,k)}
（RbMain.rb_universal_criterion/rb_bThreshold_isGreatest，见证作用用
Baire 纲替代原文 Bernoulli 测度论证，RbBaire）、普通多色数
rb_ordinary_iff、等差形状阈值 q-1（rb_arith_bThreshold）、共线
ℤ^d 形状（RbCollinear）；§4 例子 T={0,1,2,4} 有限计算 RbExample
（P(T,2)∋1、P(T,3)={3,6}、P(T,4)=∅、b(T)=2、经典数 3）与本文件
作用版结论（3-染色 ⟺ 3-循环坐标、多色数 3 或 2）。
编码说明：作用以可测置换+单射可测实值函数 f 刻画（标准 Borel 空间
满足）；periodAt/bThreshold 为经典逻辑下的 noncomputable 定义。
-/
import RbMain
import RbExample

namespace Rb

open RankOnePolychromatic

variable {X : Type*} [MeasurableSpace X] [Nonempty X] (A : Action X)

/-- Borel 3-循环坐标：a(Sx)=a(x)+1 处处成立。 -/
def RbThreeCoord : Prop :=
  ∃ a : X → ZMod 3, (∀ r, MeasurableSet (a ⁻¹' {r})) ∧
    ∀ x, a (A.S x) = a x + 1

/-- §4：3-多色染色存在当且仅当 3-循环坐标存在。
正向：周期集 {3,6} 的分划中，6-片相位模 3 约化后与 3-片拼接。 -/
theorem rb_three_coloring_iff :
    (∃ c, PolyColoring A rb_T4 3 c) ↔ RbThreeCoord A := by
  classical
  constructor
  · intro hc
    obtain ⟨Y, hY, hdisj, hcover⟩ :=
      (rb_fixed_criterion A rb_shapeHyp).mp hc
    rw [rb_periods_three] at hY hdisj hcover
    have h3 : (3 : ℕ) ∈ ({3, 6} : Finset ℕ) := by decide
    have h6 : (6 : ℕ) ∈ ({3, 6} : Finset ℕ) := by decide
    obtain ⟨hinv3, hmeas3, a3, ha3meas, ha3⟩ := hY 3 h3
    obtain ⟨hinv6, hmeas6, a6, ha6meas, ha6⟩ := hY 6 h6
    have hdisj36 : Disjoint (Y 3) (Y 6) := hdisj 3 6 h3 h6 (by norm_num)
    -- 6-片相位模 3 约化
    set cast6 : ZMod 6 → ZMod 3 := ⇑(ZMod.castHom (by norm_num : (3:ℕ) ∣ 6) (ZMod 3)) with hcast
    refine ⟨fun x => if x ∈ Y 3 then a3 x else cast6 (a6 x), ?_, ?_⟩
    · intro r
      have hcastfib : MeasurableSet ((fun x => cast6 (a6 x)) ⁻¹' {r}) := by
        have : (fun x => cast6 (a6 x)) ⁻¹' {r}
            = ⋃ s ∈ {s : ZMod 6 | cast6 s = r}, a6 ⁻¹' {s} := by
          ext x
          simp [Set.mem_iUnion]
        rw [this]
        exact MeasurableSet.biUnion (Set.to_countable _)
          (fun s _ => ha6meas s)
      have heq : (fun x => if x ∈ Y 3 then a3 x else cast6 (a6 x)) ⁻¹' {r}
          = (Y 3 ∩ a3 ⁻¹' {r}) ∪ ((Y 3)ᶜ ∩ (fun x => cast6 (a6 x)) ⁻¹' {r}) := by
        ext x
        by_cases hx : x ∈ Y 3 <;> simp [hx]
      rw [heq]
      exact (hmeas3.inter (ha3meas r)).union (hmeas3.compl.inter hcastfib)
    · intro x
      by_cases hx : x ∈ Y 3
      · have hSx : A.S x ∈ Y 3 := (hinv3 x).mp hx
        simp [hx, hSx, ha3 x hx]
      · have hx6 : x ∈ Y 6 := by
          obtain ⟨p, hp, hxp⟩ := hcover x
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact absurd hxp hx
          · exact hxp
        have hSx6 : A.S x ∈ Y 6 := (hinv6 x).mp hx6
        have hSx : A.S x ∉ Y 3 := by
          intro hcon
          exact Set.disjoint_left.mp hdisj36 hcon hSx6
        simp only [hx, hSx, ↓reduceIte]
        rw [ha6 x hx6]
        simp [hcast, map_add]
  · rintro ⟨a, hameas, ha⟩
    apply (rb_fixed_criterion A rb_shapeHyp).mpr
    refine ⟨fun p => if p = 3 then Set.univ else ∅, ?_, ?_, ?_⟩
    · intro p hp
      rw [rb_periods_three] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp only [↓reduceIte]
        exact ⟨fun x => by simp, MeasurableSet.univ, a, hameas,
          fun x _ => ha x⟩
      · simp only [show ¬(6 : ℕ) = 3 by norm_num, ↓reduceIte]
        exact rb_pcyclic_empty A 6
    · intro p q hp hq hpq
      rw [rb_periods_three] at hp hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hpq
      · simp
      · simp
      · exact absurd rfl hpq
    · intro x
      exact ⟨3, by rw [rb_periods_three]; decide, by simp⟩

/-- §4：每个自由 Borel 作用上 2-染色总存在、4-染色永不存在，
3-染色存在与否由 3-循环坐标决定——多色数是 3 或 2。 -/
theorem rb_T4_number :
    (∃ c, PolyColoring A rb_T4 2 c) ∧
    ¬ (∃ c, PolyColoring A rb_T4 4 c) ∧
    ((∃ c, PolyColoring A rb_T4 3 c) ↔ RbThreeCoord A) := by
  refine ⟨?_, ?_, rb_three_coloring_iff A⟩
  · -- 1 ∈ P(T,2) 给单片分划（其余片空）
    apply (rb_fixed_criterion A rb_shapeHyp).mpr
    refine ⟨fun p => if p = 1 then Set.univ else ∅, ?_, ?_, ?_⟩
    · intro p hp
      by_cases hp1 : p = 1
      · subst hp1
        simp only [↓reduceIte]
        exact rb_pcyclic_univ_one A
      · simp only [hp1, ↓reduceIte]
        exact rb_pcyclic_empty A p
    · intro p q _ _ hpq
      by_cases hp1 : p = 1 <;> by_cases hq1 : q = 1
      · exact absurd (hp1.trans hq1.symm) hpq
      · simp [hp1, hq1]
      · simp [hp1, hq1]
      · simp [hp1, hq1]
    · exact fun x => ⟨1, rb_one_mem_periods_two, by simp⟩
  · intro hc
    obtain ⟨Y, -, -, hcover⟩ := (rb_fixed_criterion A rb_shapeHyp).mp hc
    rw [rb_periods_four] at hcover
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨p, hp, -⟩ := hcover x
    simp at hp

end Rb
