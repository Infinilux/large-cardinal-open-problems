/- 整题形式化 evasive-fields 模块 5/5：原文全部结论。
total_dense_graph：ℂ 的稠密子域是全函数 ℝ→ℝ 的图；
total_dense_graph_realQ：加强版，与实轴交恰为 ℚ。无 sorry，标准三公理。 -/
import MathlibEnv.KubaRecursion
import Mathlib.Topology.Instances.Complex

noncomputable section
open Cardinal Polynomial IntermediateField
namespace Kuba

theorem final_nonreal : ∃ z ∈ finalField, z.im ≠ 0 := by
  by_contra h
  push Not at h
  have hz : ∀ i : Index, generators i = 0 := by
    intro i
    have hi : generators i ∈ finalField := after_le_final i
      (IntermediateField.mem_adjoin_of_mem ℚ ⟨i,Set.mem_Iic.mpr le_rfl,rfl⟩)
    by_cases hout : Outside (before i).toSubfield (enumeration i)
    · have hs : (selectPoint (before i).toSubfield (enumeration i)).im ≠ 0 :=
        (selectPoint_spec ⟨before_good i,hout,before_small i⟩).2.1
      rw [generator_eq] at hi ⊢
      exact False.elim (hs (h _ hi))
    · rw [generator_eq]
      exact selectPoint_zero (fun hh => hout hh.2.1)
  have hb : finalField = ⊥ := by
    apply le_antisymm _ bot_le
    apply iSup_le
    intro i
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨j,_,rfl⟩
    rw [hz]
    exact zero_mem _
  have hs : Function.Surjective (fun r : ℚ => (r : ℝ)) := by
    intro a
    obtain ⟨z,hz,hr⟩ := final_real_surj a
    rw [hb] at hz
    obtain ⟨r,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact ⟨r,by simpa using hr⟩
  have hc := mk_le_of_surjective hs
  rw [mk_real] at hc
  exact aleph0_lt_continuum.not_ge (hc.trans mk_le_aleph0)

theorem dense_of_nonreal {K : Subfield ℂ} (h : ∃ z ∈ K, z.im ≠ 0) :
    Dense (K : Set ℂ) := by
  have ht : K.topologicalClosure = ⊤ := by
    rcases Complex.subfield_eq_of_closed K.isClosed_topologicalClosure with hreal | htop
    · obtain ⟨z,hz,hzi⟩ := h
      have hzm := K.le_topologicalClosure hz
      rw [hreal] at hzm
      obtain ⟨a,rfl⟩ := hzm
      exact False.elim (hzi (Complex.ofReal_im _))
    · exact htop
  exact dense_iff_closure_eq.mpr (show closure (K : Set ℂ) = Set.univ by
    change (K.topologicalClosure : Set ℂ) = Set.univ
    rw [ht]
    rfl)

theorem final_injective :
    Function.Injective (fun z : finalField => (z : ℂ).re) := by
  intro z w h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply final_good ((z : ℂ) - (w : ℂ)) (finalField.sub_mem z.property w.property)
  simp [Complex.sub_re,h]

theorem final_surjective :
    Function.Surjective (fun z : finalField => (z : ℂ).re) := by
  intro a
  obtain ⟨z,hz,hr⟩ := final_real_surj a
  exact ⟨⟨z,hz⟩,hr⟩

def realEquiv : finalField ≃ ℝ := Equiv.ofBijective _ ⟨final_injective, final_surjective⟩

/-- The actual total real function whose graph is the constructed subfield of ℂ. -/
def graphFunction (a : ℝ) : ℝ := ((realEquiv.symm a : finalField) : ℂ).im

theorem graph_iff (z : ℂ) : z ∈ finalField ↔ z.im = graphFunction z.re := by
  constructor
  · intro hz
    change z.im = ((realEquiv.symm (realEquiv ⟨z,hz⟩) : finalField) : ℂ).im
    rw [Equiv.symm_apply_apply]
  · intro h
    let w : finalField := realEquiv.symm z.re
    have hr : (w : ℂ).re = z.re := realEquiv.apply_symm_apply z.re
    have hi : (w : ℂ).im = z.im := h.symm
    have he : (w : ℂ) = z := Complex.ext hr hi
    exact he ▸ w.property

/-- Kuba's literal total-domain question following Proposition 1: an actual
dense subfield of ℂ which is the graph of a total function ℝ → ℝ. -/
theorem total_dense_graph :
    ∃ (K : Subfield ℂ) (f : ℝ → ℝ), Dense (K : Set ℂ) ∧
      ∀ z : ℂ, z ∈ K ↔ z.im = f z.re := by
  refine ⟨finalField.toSubfield, graphFunction,
    dense_of_nonreal final_nonreal, ?_⟩
  exact graph_iff

/-- 原文加强版：稠密图域场且与实轴交恰为 ℚ。 -/
theorem total_dense_graph_realQ :
    ∃ (K : Subfield ℂ) (f : ℝ → ℝ), Dense (K : Set ℂ) ∧
      (∀ z : ℂ, z ∈ K ↔ z.im = f z.re) ∧
      (∀ z : ℂ, z ∈ K ∧ z.im = 0 ↔ ∃ r : ℚ, z = (r : ℂ)) := by
  refine ⟨finalField.toSubfield, graphFunction,
    dense_of_nonreal final_nonreal, graph_iff, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨hz,him⟩
    exact final_realQ z hz him
  · rintro ⟨r,rfl⟩
    exact ⟨SubfieldClass.ratCast_mem _ r, by simp⟩

#print axioms total_dense_graph_realQ
end Kuba
