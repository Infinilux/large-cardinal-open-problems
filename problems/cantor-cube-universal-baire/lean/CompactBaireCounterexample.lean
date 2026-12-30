import MeasureStone

open Set Filter Topology MeasureTheory Function
open scoped ENNReal unitInterval
namespace CantorCube
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
noncomputable section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- For a dense open set, some one Borel test is contained in it and loses arbitrarily
little measure. Construct a maximal disjoint family of qualifying Borel sets. -/
theorem dense_open_approx (U : Set (Stone μ)) (hU : IsOpen U) (hD : Dense U)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ B : BSet X, clopen μ B ⊆ U ∧ μ (B.1ᶜ) < ε := by
  classical
  let P (F : Set (BSet X)) : Prop :=
    (∀ B ∈ F, 0 < μ B.1 ∧ clopen μ B ⊆ U) ∧ F.PairwiseDisjoint Subtype.val
  have h0 : P ∅ := by simp [P, Set.PairwiseDisjoint, Set.Pairwise]
  have hex := zorn_subset_nonempty {F | P F} (by
    intro c hc hchain hn
    refine ⟨⋃₀ c, ?_, fun F hF => subset_sUnion_of_mem hF⟩
    constructor
    · intro B hB
      obtain ⟨F,hF,hBF⟩ := mem_sUnion.mp hB
      exact (hc hF).1 B hBF
    · intro B hB C hC hne
      obtain ⟨F,hF,hBF⟩ := mem_sUnion.mp hB
      obtain ⟨G,hG,hCG⟩ := mem_sUnion.mp hC
      rcases hchain.total hF hG with h | h
      · exact (hc hG).2 (h hBF) hCG hne
      · exact (hc hF).2 hBF (h hCG) hne) ∅ h0
  obtain ⟨F,_,hmax⟩ := hex
  have hF : P F := hmax.1
  have hd : Pairwise (Disjoint on fun b : F => b.1.1) := by
    intro a b h
    exact hF.2 a.2 b.2 (fun heq => h (Subtype.ext heq))
  have hcount : Countable F := by
    have H := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
      (fun b : F => b.1.2) hd
    rw [show {b : F | 0 < μ b.1.1} = univ by ext b; simp [(hF.1 b.1 b.2).1]] at H
    exact countable_univ_iff.mp H
  let C : BSet X := ⟨⋃ b : F, b.1.1, MeasurableSet.iUnion fun b => b.1.2⟩
  have hCfull : μ C.1ᶜ = 0 := by
    by_contra hz
    let D := complB C
    have hDpos : 0 < μ D.1 := pos_iff_ne_zero.mpr hz
    have hn := (clopen_nonempty μ D).mpr hDpos
    obtain ⟨t,htD,htU⟩ := hD.inter_open_nonempty _ (clopen_isClopen μ D).2 hn
    obtain ⟨B,htB,hBs⟩ := clopen_basis μ (clopen μ D ∩ U)
      ((clopen_isClopen μ D).2.inter hU) t ⟨htD,htU⟩
    let E := interB D B
    have htE : t ∈ clopen μ E := by rw [clopen_inter]; exact ⟨htD,htB⟩
    have hEpos := (clopen_nonempty μ E).mp ⟨t,htE⟩
    have hEU : clopen μ E ⊆ U :=
      fun s hs => (hBs (clopen_mono μ (B := E) (C := B) inter_subset_right hs)).2
    have hdis (b : BSet X) (hb : b ∈ F) : Disjoint E.1 b.1 := by
      apply disjoint_left.mpr
      intro x hx hxb
      exact hx.1 (mem_iUnion.mpr ⟨⟨b,hb⟩,hxb⟩)
    have hnew : P (insert E F) := by
      constructor
      · intro b hb
        rcases hb with heq | hb
        · subst b; exact ⟨hEpos,hEU⟩
        · exact hF.1 b hb
      · intro a ha b hb hab
        rcases ha with rfl | ha
        · rcases hb with h | hb
          · exfalso; exact hab h.symm
          · exact hdis b hb
        · rcases hb with rfl | hb
          · exact (hdis a ha).symm
          · exact hF.2 ha hb hab
    have hEF := Maximal.mem_of_prop_insert hmax hnew
    have hself := hdis E hEF
    have : E.1 = ∅ := disjoint_self.mp hself
    rw [this, measure_empty] at hEpos
    exact lt_irrefl _ hEpos
  have hsum : (∑' b : F, μ b.1.1) = 1 := by
    have hC : μ C.1 = 1 := by
      have H := measure_add_measure_compl (μ := μ) C.2
      rwa [hCfull, add_zero, measure_univ] at H
    have hm := measure_iUnion (μ := μ) (f := fun b : F => b.1.1) hd (fun b => b.1.2)
    exact hm.symm.trans hC
  have hfinset : ∃ s : Finset F, 1 - ε < ∑ b ∈ s, μ b.1.1 := by
    have hlt : 1 - ε < (1 : ℝ≥0∞) := by
      exact ENNReal.sub_lt_self (by norm_num) (by norm_num) he.ne'
    have hlt' : 1 - ε < (∑' b : F, μ b.1.1) := hlt.trans_eq hsum.symm
    rwa [tsum_eq_iSup_sum, lt_iSup_iff] at hlt'
  obtain ⟨s,hs⟩ := hfinset
  let B : BSet X := ⟨⋃ b ∈ s, b.1.1,
    MeasurableSet.biUnion s.finite_toSet.countable fun b _ => b.1.2⟩
  refine ⟨B, ?_, ?_⟩
  · intro t ht
    have ht' := (clopen_read μ t B).mp ht
    obtain ⟨b,hbs,htb⟩ := (Ultrafilter.finite_biUnion_mem_iff s.finite_toSet).mp ht'
    exact (hF.1 b.1 b.2).2 ((clopen_read μ t b.1).mpr htb)
  · have hBM := measure_biUnion_finset (μ := μ) (hd.set_pairwise (s : Set F)) (fun b _ => b.1.2)
    have hh : 1 - ε < μ B.1 := hs.trans_eq hBM.symm
    by_contra hnot
    have hle : ε ≤ μ B.1ᶜ := le_of_not_gt hnot
    have hε1 : ε ≤ 1 := hle.trans (by simpa using (measure_mono (μ := μ) (subset_univ B.1ᶜ)))
    have hεfin : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
    have hsumB := measure_add_measure_compl (μ := μ) B.2
    rw [measure_univ] at hsumB
    have hadd : ε + μ B.1 ≤ 1 := by
      calc
        ε + μ B.1 ≤ μ B.1ᶜ + μ B.1 := add_le_add hle le_rfl
        _ = 1 := by rwa [add_comm]
    exact (not_le_of_gt hh) ((ENNReal.le_sub_iff_add_le_left hεfin hε1).mpr hadd)


/-- A positive Boolean test has a positive subtest avoiding an arbitrary meagre set. -/
theorem avoid_meagre (B : BSet X) (hB : 0 < μ B.1) {M : Set (Stone μ)} (hM : IsMeagre M) :
    ∃ C : BSet X, 0 < μ C.1 ∧ clopen μ C ⊆ clopen μ B ∧ Disjoint (clopen μ C) M := by
  classical
  obtain ⟨F,hF,hFc,hFM⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hM
  let : Countable F := hFc
  obtain ⟨ε,hε,hεsum⟩ := ENNReal.exists_pos_sum_of_countable' hB.ne' F
  have H (s : F) : ∃ D : BSet X, clopen μ D ⊆ (closure s.1)ᶜ ∧ μ D.1ᶜ < ε s := by
    apply dense_open_approx μ _ isClosed_closure.isOpen_compl
    · exact interior_eq_empty_iff_dense_compl.mp (hF s.1 s.2)
    · exact hε s
  choose D hD hDμ using H
  let R : Set X := ⋃ s : F, (D s).1ᶜ
  have hR : MeasurableSet R := MeasurableSet.iUnion fun s => (D s).2.compl
  have hRlt : μ R < μ B.1 := (measure_iUnion_le _).trans_lt
    ((tsum_le_tsum fun s => (hDμ s).le).trans_lt hεsum)
  let C : BSet X := ⟨B.1 \ R, B.2.diff hR⟩
  have hCp : 0 < μ C.1 := by
    by_contra h
    have hz : μ C.1 = 0 := bot_unique (le_of_not_gt h)
    have hh := measure_sdiff_add_inter B.1 hR (μ := μ)
    change μ C.1 + μ (B.1 ∩ R) = μ B.1 at hh
    rw [hz, zero_add] at hh
    exact (not_le_of_gt hRlt) (hh ▸ measure_mono inter_subset_right)
  refine ⟨C,hCp,clopen_mono μ sdiff_subset,disjoint_left.mpr ?_⟩
  intro t ht hm
  obtain ⟨s,hs,hts⟩ := mem_sUnion.mp (hFM hm)
  have hcD : C.1 ⊆ (D ⟨s,hs⟩).1 := by
    intro x hx
    by_contra h
    exact hx.2 (mem_iUnion.mpr ⟨⟨s,hs⟩,h⟩)
  exact hD ⟨s,hs⟩ (clopen_mono μ hcD ht) (subset_closure hts)

variable [μ.InnerRegularCompactLTTop]

theorem not_baire_limit_preimage {S : Set X} (hS : BothHit μ S) :
    ¬ BaireMeasurableSet (limit μ ⁻¹' S) := by
  classical
  intro h
  obtain ⟨U,hU,heq⟩ := h.residualEq_isOpen
  rw [Filter.eventuallyEqSet_iff] at heq
  let E : Set (Stone μ) := {t | limit μ t ∈ S ↔ t ∈ U}
  have hE : E ∈ residual (Stone μ) := heq
  have hmeagre : IsMeagre Eᶜ := by simpa [IsMeagre] using hE
  by_cases hn : U.Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨B,htB,hsub⟩ := clopen_basis μ U hU t ht
    obtain ⟨C,hCp,hCB,hCE⟩ := avoid_meagre μ B ((clopen_nonempty μ B).mp ⟨t,htB⟩) hmeagre
    have hL : IsClosed (limit μ '' clopen μ C) :=
      ((clopen_isClopen μ C).1.isCompact.image (continuous_limit μ)).isClosed
    obtain ⟨x,hxS,⟨s,hs,rfl⟩⟩ := (hS _ hL.measurableSet (positive_image μ C hCp)).2
    have hsE : s ∈ E := by
      by_contra h; exact disjoint_left.mp hCE hs h
    exact hxS (hsE.mpr (hsub (hCB hs)))
  · let B : BSet X := ⟨univ,MeasurableSet.univ⟩
    obtain ⟨C,hCp,hCB,hCE⟩ := avoid_meagre μ B (by simp [B]) hmeagre
    have hL : IsClosed (limit μ '' clopen μ C) :=
      ((clopen_isClopen μ C).1.isCompact.image (continuous_limit μ)).isClosed
    obtain ⟨x,hxS,⟨s,hs,rfl⟩⟩ := (hS _ hL.measurableSet (positive_image μ C hCp)).1
    have hsE : s ∈ E := by
      by_contra h; exact disjoint_left.mp hCE hs h
    exact hn ⟨s,hsE.mp hxS⟩

/-- Compact-universal Baireness always implies the Cantor-cube condition. -/
theorem compact_implies_all_cubes.{u,v} {Z : Type v} [TopologicalSpace Z] {A : Set Z}
    (h : ∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] (f : Y → Z),
        Continuous f → BaireMeasurableSet (f ⁻¹' A)) :
    ∀ (J : Type u) (f : Cube J → Z), Continuous f → BaireMeasurableSet (f ⁻¹' A) :=
  fun J f hf => h (Cube J) f hf

/-- Exact negative answer to the universal equivalence in Elekes–Pálfy Q14.9.
The additional hypothesis is CH, as in the paper proof. The target is the actual Polish unit
interval, and the compact test is an explicitly constructed compact Hausdorff space.
The domain universe is arbitrary, and the counterexample lifts into it. -/
theorem question14_9.{u} (ch : (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1) :
    ∃ S : Set I,
      (∀ (J : Type u) (f : Cube J → I), Continuous f → BaireMeasurableSet (f ⁻¹' S)) ∧
      ¬ (∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] (f : Y → I),
        Continuous f → BaireMeasurableSet (f ⁻¹' S)) := by
  obtain ⟨S,hS,hHit⟩ := sierpinski_ch (volume : Measure I) ch
  refine ⟨S,fun _ _ hf => all_cubes_of_nat (sierpinski_natTest hS) hf,?_⟩
  intro h
  let E : ULift.{u} (Stone (volume : Measure I)) ≃ₜ Stone (volume : Measure I) := Homeomorph.ulift
  let p := limit (volume : Measure I)
  have ht := h (ULift.{u} (Stone (volume : Measure I))) (p ∘ E) ((continuous_limit _).comp E.continuous)
  have hpre := BaireMeasurableSet.preimage E.symm.continuous E.symm.isOpenMap ht
  have hEq : E.symm ⁻¹' ((p ∘ E) ⁻¹' S) = p ⁻¹' S := by
    ext x; simp [Function.comp_def]
  rw [hEq] at hpre
  exact not_baire_limit_preimage (volume : Measure I) hHit hpre

#print axioms question14_9
#print axioms all_cubes_iff_nat

end
end CantorCube
