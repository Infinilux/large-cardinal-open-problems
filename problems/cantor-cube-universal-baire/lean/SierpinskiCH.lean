import CubeFactorization
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Baire.Lemmas

open Set Filter Topology MeasureTheory Cardinal Ordinal
open scoped unitInterval ENNReal
namespace CantorCube
set_option maxHeartbeats 1000000

abbrev BSet (X : Type*) [MeasurableSpace X] := {B : Set X // MeasurableSet B}

noncomputable def interB {X : Type*} [MeasurableSpace X] (B C : BSet X) : BSet X :=
  ⟨B.1 ∩ C.1, B.2.inter C.2⟩
noncomputable def complB {X : Type*} [MeasurableSpace X] (B : BSet X) : BSet X :=
  ⟨B.1ᶜ, B.2.compl⟩

theorem borel_cardinal {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] : #(BSet X) ≤ 𝔠 := by
  obtain ⟨b, hb, _, hbase⟩ := TopologicalSpace.exists_countable_basis X
  have hbc : #b ≤ 𝔠 := (le_aleph0_iff_set_countable.mpr hb).trans aleph0_le_continuum
  have hme : ‹MeasurableSpace X› = MeasurableSpace.generateFrom b :=
    BorelSpace.measurable_eq.trans hbase.borel_eq_generateFrom
  change #{B : Set X | MeasurableSet B} ≤ 𝔠
  rw [show {B : Set X | MeasurableSet B} =
      {B : Set X | @MeasurableSet X (MeasurableSpace.generateFrom b) B} by
        ext B; exact hme ▸ Iff.rfl]
  exact MeasurableSpace.cardinal_measurableSet_le_continuum hbc

abbrev W := (ω₁ : Ordinal.{0}).ToType

theorem countable_initial (i : W) : (Iio i).Countable := by
  let f : W → Ordinal := fun j => j.toOrd
  have hf : Function.Injective f := fun a b hab =>
    Ordinal.ToType.mk.symm.injective (Subtype.ext hab)
  have hc := (Cardinal.countable_Iio_of_lt_omega_one i.toOrd.property).preimage hf
  exact hc.mono (by
    intro j hj
    change j.toOrd.val < i.toOrd.val
    exact (Ordinal.ToType.mk.symm.lt_iff_lt).mpr hj)

theorem countable_initial_closed (i : W) : (Iic i).Countable :=
  (countable_initial i).insert i |>.mono (by
    intro x hx
    change x ≤ i at hx
    rcases lt_or_eq_of_le hx with h | h
    · exact Or.inr h
    · exact Or.inl h)

theorem positive_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NullSingletonClass μ] {B : Set X} (hB : 0 < μ B) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y := by
  have hne : B.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.mp h, measure_empty] at hB; exact lt_irrefl _ hB
  obtain ⟨x, hx⟩ := hne
  have hp : 0 < μ (B \ {x}) := by rwa [measure_sdiff_null (measure_singleton x)]
  have hne' : (B \ {x}).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.mp h, measure_empty] at hp; exact lt_irrefl _ hp
  obtain ⟨y, hy, hn⟩ := hne'
  exact ⟨x, hx, y, hy, fun he => hn (mem_singleton_iff.mpr he.symm)⟩

def Sierpinski {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) : Prop :=
  ∀ N : Set X, μ N = 0 → (S ∩ N).Countable

def BothHit {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) : Prop :=
  ∀ B : Set X, MeasurableSet B → 0 < μ B → (S ∩ B).Nonempty ∧ (Sᶜ ∩ B).Nonempty

/-- CH yields a Sierpiński set meeting, and missing, each positive Borel set. -/
theorem sierpinski_ch {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ S : Set X, Sierpinski μ S ∧ BothHit μ S := by
  classical
  have hcard : #(BSet X) ≤ #W := by
    rw [Cardinal.mk_toType, Ordinal.card_omega, ← ch]
    exact borel_cardinal
  let e := Classical.choice ((Cardinal.le_def (BSet X) W).mp hcard)
  let E (i : W) : BSet X :=
    if h : ∃ B, e B = i then Classical.choose h else ⟨∅, MeasurableSet.empty⟩
  have hE (B : BSet X) : E (e B) = B := by
    unfold E
    rw [dite_eq_left (show ∃ C, e C = e B from ⟨B, rfl⟩)]
    exact e.injective (Classical.choose_spec (show ∃ C, e C = e B from ⟨B, rfl⟩))
  let N (i : W) := if μ (E i).1 = 0 then (E i).1 else ∅
  let P (i : W) := if 0 < μ (E i).1 then (E i).1 else univ
  have hN : ∀ i, μ (N i) = 0 := by
    intro i; unfold N; split <;> simp_all
  have hP : ∀ i, 0 < μ (P i) := by
    intro i; unfold P; split <;> simp_all
  let Bad (i : W) (prev : (j : W) → j < i → X × X) : Set X :=
    (⋃ j : Iic i, N j.1) ∪
      (⋃ j : Iio i, ({(prev j.1 j.2).1, (prev j.1 j.2).2} : Set X))
  have hBad (i : W) (prev : (j : W) → j < i → X × X) : μ (Bad i prev) = 0 := by
    let : Countable (Iic i) := countable_initial_closed i
    let : Countable (Iio i) := countable_initial i
    apply measure_union_null
    · exact measure_iUnion_null fun j => hN j.1
    · exact measure_iUnion_null fun j => ((Set.finite_singleton _).insert _).countable.measure_zero μ
  let Step (i : W) (prev : (j : W) → j < i → X × X) : X × X :=
    let hh := positive_two (μ := μ) (B := P i \ Bad i prev) (by
      rw [measure_sdiff_null (hBad i prev)]; exact hP i)
    (Classical.choose hh, Classical.choose (Classical.choose_spec hh).2)
  have step_spec (i : W) (prev : (j : W) → j < i → X × X) :
      (Step i prev).1 ∈ P i \ Bad i prev ∧
      (Step i prev).2 ∈ P i \ Bad i prev ∧ (Step i prev).1 ≠ (Step i prev).2 := by
    let hh := positive_two (μ := μ) (B := P i \ Bad i prev) (by
      rw [measure_sdiff_null (hBad i prev)]; exact hP i)
    change (Classical.choose hh) ∈ _ ∧ (Classical.choose (Classical.choose_spec hh).2) ∈ _ ∧ _
    exact ⟨(Classical.choose_spec hh).1, Classical.choose_spec (Classical.choose_spec hh).2⟩
  let F : W → X × X := wellFounded_lt.fix Step
  have hF (i : W) : (F i).1 ∈ P i \ Bad i (fun j _ => F j) ∧
      (F i).2 ∈ P i \ Bad i (fun j _ => F j) ∧ (F i).1 ≠ (F i).2 := by
    have h : F i = Step i (fun j _ => F j) := WellFounded.fix_eq _ _ _
    rw [h]
    exact step_spec i (fun j _ => F j)
  let S : Set X := range (fun i => (F i).1)
  have second_not (i : W) : (F i).2 ∉ S := by
    rintro ⟨j, hj⟩
    rcases lt_trichotomy j i with h | heq | h
    · exact (hF i).2.1.2 (Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩, by simp [hj]⟩))
    · subst j; exact (hF i).2.2 hj
    · exact (hF j).1.2 (Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩, by simp [hj]⟩))
  refine ⟨S, ?_, ?_⟩
  · intro A ha
    obtain ⟨B, hAB, hBm, hB⟩ := exists_measurable_superset_of_null ha
    let i := e ⟨B,hBm⟩
    have hNi : N i = B := by simp [N, i, hE, hB]
    have hsub : S ∩ A ⊆ (fun j => (F j).1) '' Iio i := by
      rintro x ⟨⟨j, rfl⟩, hx⟩
      by_cases hj : j < i
      · exact ⟨j,hj,rfl⟩
      · exact False.elim ((hF j).1.2 (Or.inl (mem_iUnion.mpr
          ⟨⟨i, le_of_not_gt hj⟩, by rw [hNi]; exact hAB hx⟩)))
    exact ((countable_initial i).image _).mono hsub
  · intro B hBm hB
    let i := e ⟨B,hBm⟩
    have hPi : P i = B := by simp [P, i, hE, hB]
    exact ⟨⟨(F i).1, ⟨i,rfl⟩, hPi ▸ (hF i).1.1⟩,
      ⟨(F i).2, second_not i, hPi ▸ (hF i).2.1.1⟩⟩

/-- The preimage of a countable set under a continuous function is Borel. -/
theorem countable_preimage_baire {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [T1Space X] {f : Y → X} (hf : Continuous f) {A : Set X} (hA : A.Countable) :
    BaireMeasurableSet (f ⁻¹' A) := by
  borelize Y X
  exact (hf.measurable hA.measurableSet).baireMeasurableSet

theorem sierpinski_natTest {S : Set I} (hS : Sierpinski (volume : Measure I) S) : NatTest S := by
  intro f hf
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense (Cube ℕ)
  have hdnull : volume (f '' D) = (0 : ℝ≥0∞) := (hDc.image f).measure_zero _
  obtain ⟨N,hNsub,hNzero,hNG⟩ : ∃ N : Set I, f '' D ⊆ N ∧ volume N = 0 ∧ IsGδ N := by
    have H (n : ℕ) : ∃ U : Set I, f '' D ⊆ U ∧ IsOpen U ∧
        volume U < ((2 : ℝ≥0∞)⁻¹)^n := by
      apply Set.exists_isOpen_lt_of_lt
      rw [hdnull]
      exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    choose U hU ho hm using H
    refine ⟨⋂ n, U n, subset_iInter hU, ?_, .iInter fun n => (ho n).isGδ⟩
    -- A nonnegative quantity bounded by all dyadic powers is zero.
    apply le_antisymm _ bot_le
    have ht : Tendsto (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹)^n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact ge_of_tendsto ht (Eventually.of_forall fun n =>
      (measure_mono (iInter_subset U n)).trans (hm n).le)
  have hdense : Dense (f ⁻¹' N) := hDd.mono fun x hx => hNsub (mem_image_of_mem f hx)
  have hres : f ⁻¹' N ∈ residual (Cube ℕ) := residual_of_dense_Gδ (hNG.preimage hf) hdense
  have hB : BaireMeasurableSet (f ⁻¹' (S ∩ N)) :=
    countable_preimage_baire hf (hS N hNzero)
  have he : f ⁻¹' (S ∩ N) =ᵇ f ⁻¹' S := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hres] with x hx
    simp only [mem_preimage, mem_inter_iff]
    exact and_iff_left hx
  exact hB.congr he

end CantorCube
