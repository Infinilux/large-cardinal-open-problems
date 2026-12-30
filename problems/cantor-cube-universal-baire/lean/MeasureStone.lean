import SierpinskiCH
import Mathlib.Topology.Compactification.StoneCech

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CantorCube
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
noncomputable section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X)

def supportedUltrafilters : Set (Ultrafilter X) := {u | (u : Filter X) ≤ ae μ}

theorem isClosed_supported : IsClosed (supportedUltrafilters μ) := by
  classical
  have hEq : supportedUltrafilters μ = ⋂ s : {s : Set X // s ∈ ae μ}, {u | s.1 ∈ u} := by
    ext u
    simp only [supportedUltrafilters, mem_ofPred_eq, mem_iInter, Filter.le_def]
    exact ⟨fun h s => h s.1 s.2, fun h s hs => h ⟨s,hs⟩⟩
  rw [hEq]
  exact isClosed_iInter fun s => ultrafilter_isClosed_basic s.1

noncomputable def bits (u : Ultrafilter X) : Cube (BSet X) := by
  classical
  exact fun B => decide (B.1 ∈ u)

theorem continuous_bits : Continuous (bits : Ultrafilter X → Cube (BSet X)) := by
  classical
  apply continuous_pi
  intro B
  apply continuous_def.mpr
  intro V hV
  have he : (fun u : Ultrafilter X => bits u B) ⁻¹' V =
      ⋃ b ∈ V, {u : Ultrafilter X | bits u B = b} := by ext u; simp
  rw [he]
  apply isOpen_biUnion
  intro b _
  cases b
  · have he' : {u : Ultrafilter X | bits u B = false} = {u | B.1ᶜ ∈ u} := by
      ext u; simp [bits, Ultrafilter.compl_mem_iff_notMem]
    rw [he']; exact ultrafilter_isOpen_basic _
  · have he' : {u : Ultrafilter X | bits u B = true} = {u | B.1 ∈ u} := by
      ext u; simp [bits]
    rw [he']; exact ultrafilter_isOpen_basic _

/-- Actual compact space of measure-supported Boolean Borel evaluations. -/
def StoneCarrier : Set (Cube (BSet X)) := bits '' supportedUltrafilters μ
abbrev Stone := (StoneCarrier μ : Set (Cube (BSet X)))

theorem compact_stone : IsCompact (StoneCarrier μ) :=
  (isClosed_supported μ).isCompact.image continuous_bits

instance : CompactSpace (Stone μ) := isCompact_iff_compactSpace.mp (compact_stone μ)

noncomputable def rep (t : Stone μ) : Ultrafilter X := Classical.choose t.2

theorem supported_rep (t : Stone μ) : (rep μ t : Filter X) ≤ ae μ :=
  (Classical.choose_spec t.2).1

theorem bits_rep (t : Stone μ) : bits (rep μ t) = t.1 :=
  (Classical.choose_spec t.2).2

def clopen (B : BSet X) : Set (Stone μ) := {t | t.1 B = true}

theorem clopen_read (t : Stone μ) (B : BSet X) : t ∈ clopen μ B ↔ B.1 ∈ rep μ t := by
  classical
  change t.1 B = true ↔ _
  rw [← bits_rep μ t]
  simp [bits]

theorem clopen_isClopen (B : BSet X) : IsClopen (clopen μ B) := by
  change IsClopen ((fun t : Stone μ => t.1 B) ⁻¹' {true})
  have hc : Continuous (fun t : Stone μ => t.1 B) := (continuous_apply B).comp continuous_subtype_val
  exact ⟨(isClosed_discrete {true}).preimage hc, (isOpen_discrete {true}).preimage hc⟩

theorem clopen_mono {B C : BSet X} (h : B.1 ⊆ C.1) : clopen μ B ⊆ clopen μ C := by
  intro t ht
  exact (clopen_read μ t C).2 (Filter.mem_of_superset ((clopen_read μ t B).1 ht) h)

theorem clopen_inter (B C : BSet X) :
    clopen μ (interB B C) = clopen μ B ∩ clopen μ C := by
  ext t
  simp only [mem_inter_iff, clopen_read, interB]
  exact Filter.inter_mem_iff

theorem clopen_compl (B : BSet X) :
    clopen μ (complB B) = (clopen μ B)ᶜ := by
  ext t
  simp [clopen_read, complB, Ultrafilter.compl_mem_iff_notMem]

theorem clopen_nonempty (B : BSet X) : (clopen μ B).Nonempty ↔ 0 < μ B.1 := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    have hz : μ B.1 = 0 := bot_unique (le_of_not_gt h)
    have hcompl : B.1ᶜ ∈ ae μ := by simpa [mem_ae_iff] using hz
    exact (Ultrafilter.compl_mem_iff_notMem.mp (supported_rep μ t hcompl))
      ((clopen_read μ t B).mp ht)
  · intro h
    have hm : μ.restrict B.1 ≠ 0 := by
      intro hz
      have H := Measure.restrict_apply_univ (μ := μ) B.1
      rw [hz] at H
      simp [← H] at h
    let : NeBot (ae (μ.restrict B.1)) := ae_neBot.mpr hm
    let u := Ultrafilter.of (ae (μ.restrict B.1))
    have hu : (u : Filter X) ≤ ae μ ⊓ 𝓟 B.1 := by
      rw [← ae_restrict_eq B.2]
      exact Ultrafilter.of_le _
    let t : Stone μ := ⟨bits u, ⟨u, hu.trans inf_le_left, rfl⟩⟩
    refine ⟨t, ?_⟩
    change bits u B = true
    have hb : B.1 ∈ u := (hu.trans inf_le_right) (mem_principal_self _)
    simp [bits, hb]

/-- The canonical compact-limit map; it is independent of the selected representing filter. -/
noncomputable def limit (t : Stone μ) : X := (rep μ t).lim

theorem limit_mem_closure (t : Stone μ) {B : BSet X} (h : t ∈ clopen μ B) :
    limit μ t ∈ closure B.1 :=
  mem_closure_iff_ultrafilter.mpr ⟨rep μ t, (clopen_read μ t B).mp h,
    Ultrafilter.le_nhds_lim _⟩

theorem limit_mem_closed (t : Stone μ) {B : BSet X} (hc : IsClosed B.1)
    (h : t ∈ clopen μ B) : limit μ t ∈ B.1 :=
  hc.closure_eq ▸ limit_mem_closure μ t h

theorem continuous_limit : Continuous (limit μ) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨C, hC, hc, hCU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds ht)
  let B : BSet X := ⟨C, hc.measurableSet⟩
  have hb : t ∈ clopen μ B :=
    (clopen_read μ t B).mpr (Ultrafilter.le_nhds_lim (rep μ t) hC)
  exact mem_of_superset ((clopen_isClopen μ B).2.mem_nhds hb)
    fun x hx => hCU (limit_mem_closed μ x hc hx)

/-- Finite tests of the Borel bits reduce to one Boolean Borel test. -/
theorem clopen_basis (U : Set (Stone μ)) (hU : IsOpen U) (t : Stone μ) (ht : t ∈ U) :
    ∃ B : BSet X, t ∈ clopen μ B ∧ clopen μ B ⊆ U := by
  classical
  obtain ⟨V,hVo,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨F, A, hA, hFV⟩ := isOpen_pi_iff.mp hVo t.1 ht
  let signed (b : BSet X) : BSet X := if t.1 b = true then b else complB b
  let B : BSet X := ⟨⋂ b ∈ F, (signed b).1,
    MeasurableSet.biInter F.finite_toSet.countable fun b _ => (signed b).2⟩
  have hs (b : BSet X) : (signed b).1 ∈ rep μ t := by
    unfold signed
    split
    · exact (clopen_read μ t b).mp ‹t.1 b = true›
    · apply Ultrafilter.compl_mem_iff_notMem.mpr
      exact fun hb => ‹¬ t.1 b = true› ((clopen_read μ t b).mpr hb)
  have hb : t ∈ clopen μ B := by
    apply (clopen_read μ t B).mpr
    change (⋂ b ∈ F, (signed b).1) ∈ (rep μ t : Filter X)
    exact (Filter.biInter_mem F.finite_toSet).mpr fun b _ => hs b
  refine ⟨B,hb,fun s hs' => hFV ?_⟩
  intro b hbF
  have H := (clopen_mono μ (B := B) (C := signed b)
    (iInter₂_subset b hbF)) hs'
  have he : s.1 b = t.1 b := by
    unfold signed at H
    split at H
    · rw [‹t.1 b = true›]
      exact H
    · have ht0 : t.1 b = false := Bool.eq_false_iff.mpr ‹¬ t.1 b = true›
      rw [clopen_compl] at H
      rw [ht0]
      exact Bool.eq_false_iff.mpr H
  rw [he]
  exact (hA b hbF).2

variable [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]

/-- Positive Borel tests have positive-measure compact images. -/
theorem positive_image (B : BSet X) (hB : 0 < μ B.1) :
    0 < μ (limit μ '' clopen μ B) := by
  by_contra h
  let L := limit μ '' clopen μ B
  have hL : IsClosed L := ((clopen_isClopen μ B).1.isCompact.image (continuous_limit μ)).isClosed
  have hz : μ L = 0 := bot_unique (le_of_not_gt h)
  have hp : 0 < μ (B.1 \ L) := by rwa [measure_sdiff_null hz]
  obtain ⟨C,hC,hCc,hCcl,hCμ⟩ :=
    (B.2.diff hL.measurableSet).exists_isCompact_isClosed_sdiff_lt
      (measure_ne_top μ _) hp.ne'
  have hCp : 0 < μ C := by
    by_contra h'
    have hz' : μ C = 0 := bot_unique (le_of_not_gt h')
    rw [measure_sdiff_null hz'] at hCμ
    exact lt_irrefl _ hCμ
  let D : BSet X := ⟨C,hCcl.measurableSet⟩
  obtain ⟨t,ht⟩ := (clopen_nonempty μ D).mpr hCp
  have htB := clopen_mono μ (B := D) (C := B) (fun x hx => (hC hx).1) ht
  exact (hC (limit_mem_closed μ t hCcl ht)).2 ⟨t,htB,rfl⟩

end
end CantorCube
