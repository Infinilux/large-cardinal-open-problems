import McSuff

/-!
# 定理 2 必要性：R_G 是 v_G 的零集

原文定理 2：C_G Borel ⟺ R_G Borel。必要性由定理 1 经 v_G 零集得到。
充分性依赖 Arsenin–Kunugui Borel 投影定理，Mathlib 没有，未形式化。
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Mc

variable {X : Type*} (G : MeasurableSpace X) [mX : MeasurableSpace X]

/-- 概率测度上 v_G = 0 ⟺ 在 G 上限制相等。 -/
theorem mcV_eq_zero_iff (hG : G ≤ mX) {μ ν : @Measure X mX} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    mcV G μ ν = 0 ↔ ∀ H : Set X, MeasurableSet[G] H → μ H = ν H := by
  have hsup_nonneg : 0 ≤ ⨆ H : {H : Set X // MeasurableSet[G] H},
      ((μ H.1).toReal - (ν H.1).toReal) := by
    refine le_ciSup_of_le ⟨(1 : ℝ), ?_⟩ ⟨∅, @MeasurableSet.empty X G⟩ ?_
    · rintro _ ⟨⟨H, _⟩, rfl⟩
      have h1 : (μ H).toReal ≤ 1 := by
        have := ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ H))
        simpa using this
      have h2 : 0 ≤ (ν H).toReal := ENNReal.toReal_nonneg
      linarith
    · simp
  constructor
  · intro hV H hH
    have hsup : (⨆ H : {H : Set X // MeasurableSet[G] H},
        ((μ H.1).toReal - (ν H.1).toReal)) = 0 := by
      rw [mcV] at hV
      simp at hV
      linarith [hsup_nonneg]
    have hbdd : BddAbove (Set.range fun H : {H : Set X // MeasurableSet[G] H} =>
        ((μ H.1).toReal - (ν H.1).toReal)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨⟨H', _⟩, rfl⟩
      have h1 : (μ H').toReal ≤ 1 := by
        have := ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ H'))
        simpa using this
      have h2 : 0 ≤ (ν H').toReal := ENNReal.toReal_nonneg
      linarith
    have hle : (μ H).toReal - (ν H).toReal ≤ 0 := by
      have := le_ciSup hbdd ⟨H, hH⟩
      rw [hsup] at this
      exact this
    have hle' : (μ Hᶜ).toReal - (ν Hᶜ).toReal ≤ 0 := by
      have := le_ciSup hbdd ⟨Hᶜ, hH.compl⟩
      rw [hsup] at this
      exact this
    have hHm : MeasurableSet[mX] H := hG H hH
    have hcompl : ∀ ρ : @Measure X mX, IsProbabilityMeasure ρ →
        (ρ Hᶜ).toReal = 1 - (ρ H).toReal := by
      intro ρ hρ
      have hsum : ρ H + ρ Hᶜ = 1 := by
        rw [← measure_union disjoint_compl_right hHm.compl, Set.union_compl_self,
          measure_univ]
      have h2 := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_one] at h2
      linarith
    have heq : (μ H).toReal = (ν H).toReal := by
      have h1 := hcompl μ inferInstance
      have h2 := hcompl ν inferInstance
      linarith [hle, hle']
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ H),
        ← ENNReal.ofReal_toReal (measure_ne_top ν H), heq]
  · intro h
    rw [mcV]
    have hsup : (⨆ H : {H : Set X // MeasurableSet[G] H},
        ((μ H.1).toReal - (ν H.1).toReal)) = 0 := by
      apply le_antisymm _ hsup_nonneg
      apply ciSup_le
      rintro ⟨H, hH⟩
      rw [h H hH]
      simp
    rw [hsup]
    simp

/-- R_G Borel（假设 v_G Borel，由定理 1 必要性得到）。 -/
theorem measurableSet_RG (hG : G ≤ mX)
    (hV : Measurable fun p : McM X × McM X => mcV G p.1.1 p.2.1) :
    MeasurableSet {p : ProbabilityMeasure X × ProbabilityMeasure X |
      ∀ H : Set X, MeasurableSet[G] H → p.1.toMeasure H = p.2.toMeasure H} := by
  have hemb : Measurable fun μ : ProbabilityMeasure X =>
      (⟨μ.toMeasure, by simp⟩ : McM X) :=
    Measurable.subtype_mk measurable_subtype_coe
  have heq : {p : ProbabilityMeasure X × ProbabilityMeasure X |
        ∀ H : Set X, MeasurableSet[G] H → p.1.toMeasure H = p.2.toMeasure H}
      = (fun p : ProbabilityMeasure X × ProbabilityMeasure X =>
          mcV G p.1.toMeasure p.2.toMeasure) ⁻¹' {0} := by
    ext p
    simp only [mem_setOf_eq, mem_preimage, mem_singleton_iff]
    exact (mcV_eq_zero_iff G hG).symm
  rw [heq]
  exact (hV.comp ((hemb.comp measurable_fst).prodMk (hemb.comp measurable_snd))) (measurableSet_singleton 0)

end Mc
