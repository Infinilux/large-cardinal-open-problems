/- 整题形式化 evasive-fields 模块 4/5：原文 §2 超限递归。
连续统初始序数上良基递归、初始段基数界、定向并、Re 满射；
不变量 Good（K∩iℝ={0}）与 RealQ（K∩ℝ=ℚ）逐步保持。 -/
import MathlibEnv.KubaExtend
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Instances.RatLemmas

noncomputable section
open Cardinal Polynomial IntermediateField
namespace Kuba

abbrev Index : Type := (𝔠 : Cardinal.{0}).ord.ToType

set_option maxHeartbeats 1000000

def enumeration : Index ≃ ℝ :=
  Classical.choice (Cardinal.eq.mp (by rw [mk_ord_toType, mk_real]))

def prefixField (i : Index) (f : {j : Index // j < i} → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range f)

theorem prefixField_small (i : Index) (f : {j : Index // j < i} → ℂ) :
    #(prefixField i f) < 𝔠 := by
  have hi : #({j : Index // j < i}) < 𝔠 := by
    change #(Set.Iio i) < 𝔠
    simpa [mk_ord_toType] using (Cardinal.mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType]))
  apply (IntermediateField.cardinalMk_adjoin_le ℚ _).trans_lt
  apply max_lt (max_lt _ ((mk_range_le).trans_lt hi)) aleph0_lt_continuum
  exact mk_le_aleph0.trans_lt aleph0_lt_continuum

def selectPoint (K : Subfield ℂ) (a : ℝ) : ℂ := by
  classical
  exact if h : Good K ∧ Outside K a ∧ #K < 𝔠 then
    (extend_good K a h.1 h.2.1 h.2.2).choose else 0

theorem selectPoint_spec {K : Subfield ℂ} {a : ℝ}
    (h : Good K ∧ Outside K a ∧ #K < 𝔠) :
    (selectPoint K a).re = a ∧ (selectPoint K a).im ≠ 0 ∧
      Good (IntermediateField.adjoin K {selectPoint K a}).toSubfield ∧
      ∀ w ∈ IntermediateField.adjoin K {selectPoint K a}, w.im = 0 → w ∈ K := by
  rw [selectPoint, dite_eq_left h]
  exact (extend_good K a h.1 h.2.1 h.2.2).choose_spec

theorem selectPoint_zero {K : Subfield ℂ} {a : ℝ}
    (h : ¬ (Good K ∧ Outside K a ∧ #K < 𝔠)) : selectPoint K a = 0 := by
  simp [selectPoint,h]

def generators : Index → ℂ :=
  WellFounded.fix wellFounded_lt (fun i rec =>
    selectPoint (prefixField i (fun j => rec j.val j.property)).toSubfield (enumeration i))

def beforeSet (i : Index) : Set ℂ := generators '' Set.Iio i
def afterSet (i : Index) : Set ℂ := generators '' Set.Iic i

def before (i : Index) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (beforeSet i)
def after (i : Index) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (afterSet i)

theorem before_small (i : Index) : #(before i) < 𝔠 := by
  have h : before i = prefixField i (fun j => generators j.val) := by
    unfold before beforeSet prefixField
    congr 1
    ext x
    simp
  rw [h]
  exact prefixField_small i _

theorem generator_eq (i : Index) :
    generators i = selectPoint (before i).toSubfield (enumeration i) := by
  conv_lhs => rw [generators, WellFounded.fix_eq]
  congr 1
  apply congrArg IntermediateField.toSubfield
  unfold prefixField before beforeSet
  congr 1
  ext x
  change (∃ j : {j : Index // j < i}, generators j.val = x) ↔ _
  simp

theorem afterSet_eq (i : Index) : afterSet i = beforeSet i ∪ {generators i} := by
  ext x
  simp only [afterSet, beforeSet, Set.mem_image, Set.mem_Iic, Set.mem_Iio, Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact Or.inl ⟨j,hj,rfl⟩
    · exact Or.inr rfl
  · rintro (⟨j,hj,rfl⟩ | rfl)
    · exact ⟨j,hj.le,rfl⟩
    · exact ⟨i,le_rfl,rfl⟩

theorem after_eq (i : Index) :
    after i = (IntermediateField.adjoin (before i) {generators i}).restrictScalars ℚ := by
  rw [after,before,afterSet_eq, IntermediateField.adjoin_adjoin_left]

theorem after_mono : Monotone after := by
  intro i j h
  exact IntermediateField.adjoin.mono ℚ _ _ (Set.image_mono (Set.Iic_subset_Iic.mpr h))

theorem before_eq (i : Index) : before i = ⨆ j : {j : Index // j < i}, after j := by
  unfold before after
  rw [← IntermediateField.adjoin_iUnion]
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨j,hj⟩, ⟨j,(show j ∈ Set.Iic (↑(⟨j,hj⟩ : {j : Index // j < i})) from Set.mem_Iic.mpr le_rfl),rfl⟩⟩
  · intro hx
    obtain ⟨j, k,hk,hkx⟩ := Set.mem_iUnion.mp hx
    exact ⟨k,hk.trans_lt j.property,hkx⟩

theorem good_bot : Good ((⊥ : IntermediateField ℚ ℂ).toSubfield) := by
  intro x hx hz
  change x ∈ (⊥ : IntermediateField ℚ ℂ) at hx
  obtain ⟨r,rfl⟩ := IntermediateField.mem_bot.mp hx
  have h : (r : ℝ) = 0 := by simpa using hz
  have hr : r = 0 := by exact_mod_cast h
  simp [hr]

theorem good_iSup_chain {ι : Type} [LinearOrder ι] (F : ι → IntermediateField ℚ ℂ)
    (hm : Monotone F) (hg : ∀ i, Good (F i).toSubfield) : Good (⨆ i, F i).toSubfield := by
  cases isEmpty_or_nonempty ι with
  | inl he => rw [iSup_of_empty]; exact good_bot
  | inr hn =>
    intro x hx hz
    change x ∈ (⨆ i, F i : IntermediateField ℚ ℂ) at hx
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hm.directed_le] at hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact hg i x hi hz

theorem after_good (i : Index) : Good (after i).toSubfield := by
  refine wellFounded_lt.induction (C := fun i : Index => Good (after i).toSubfield) i ?_
  intro i ih

  have hprior : Good (before i).toSubfield := by
    rw [before_eq]
    exact good_iSup_chain _ (fun j k hjk => after_mono hjk) (fun j => ih j.val j.property)
  by_cases hout : Outside (before i).toSubfield (enumeration i)
  · have hs : Good (before i).toSubfield ∧ Outside (before i).toSubfield (enumeration i) ∧
        #((before i).toSubfield) < 𝔠 := ⟨hprior,hout,before_small i⟩
    have hp := (selectPoint_spec hs).2.2.1
    rw [after_eq, generator_eq]
    exact hp
  · have hz : generators i = 0 := by
      rw [generator_eq]
      exact selectPoint_zero (fun h => hout h.2.1)
    have he : after i = before i := by
      rw [after,before,afterSet_eq,hz,IntermediateField.adjoin_union]
      have hle : IntermediateField.adjoin ℚ ({0} : Set ℂ) ≤ IntermediateField.adjoin ℚ (beforeSet i) := by
        rw [IntermediateField.adjoin_le_iff]
        simp
      exact sup_eq_left.mpr hle
    rwa [he]
theorem before_good (i : Index) : Good (before i).toSubfield := by
  rw [before_eq]
  exact good_iSup_chain _ (fun _ _ hjk => after_mono hjk) (fun j => after_good j.val)

def RealQ (F : IntermediateField ℚ ℂ) : Prop :=
  ∀ x ∈ F, x.im = 0 → ∃ r : ℚ, x = (r : ℂ)

theorem realQ_bot : RealQ (⊥ : IntermediateField ℚ ℂ) := by
  intro x hx _
  obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp hx
  exact ⟨r, by simpa using hr.symm⟩

theorem realQ_iSup_chain {ι : Type} [LinearOrder ι] (F : ι → IntermediateField ℚ ℂ)
    (hm : Monotone F) (hg : ∀ i, RealQ (F i)) : RealQ (⨆ i, F i) := by
  cases isEmpty_or_nonempty ι with
  | inl he => rw [iSup_of_empty]; exact realQ_bot
  | inr hn =>
    intro x hx him
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hm.directed_le] at hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact hg i x hi him

theorem after_realQ (i : Index) : RealQ (after i) := by
  refine wellFounded_lt.induction (C := fun i : Index => RealQ (after i)) i ?_
  intro i ih
  have hprior : RealQ (before i) := by
    rw [before_eq]
    exact realQ_iSup_chain _ (fun j k hjk => after_mono hjk) (fun j => ih j.val j.property)
  by_cases hout : Outside (before i).toSubfield (enumeration i)
  · have hs : Good (before i).toSubfield ∧ Outside (before i).toSubfield (enumeration i) ∧
        #((before i).toSubfield) < 𝔠 := ⟨before_good i,hout,before_small i⟩
    have hp := (selectPoint_spec hs).2.2.2
    intro x hx him
    rw [after_eq, generator_eq] at hx
    exact hprior x (hp x hx him) him
  · have hz : generators i = 0 := by
      rw [generator_eq]
      exact selectPoint_zero (fun h => hout h.2.1)
    have he : after i = before i := by
      rw [after,before,afterSet_eq,hz,IntermediateField.adjoin_union]
      have hle : IntermediateField.adjoin ℚ ({0} : Set ℂ) ≤ IntermediateField.adjoin ℚ (beforeSet i) := by
        rw [IntermediateField.adjoin_le_iff]
        simp
      exact sup_eq_left.mpr hle
    rwa [he]

def finalField : IntermediateField ℚ ℂ := ⨆ i, after i

theorem final_good : Good finalField.toSubfield :=
  good_iSup_chain _ after_mono after_good

theorem final_realQ : RealQ finalField :=
  realQ_iSup_chain _ after_mono after_realQ

theorem before_le_after (i : Index) : before i ≤ after i := by
  unfold before after
  exact IntermediateField.adjoin.mono ℚ _ _ (Set.image_mono Set.Iio_subset_Iic_self)

theorem after_le_final (i : Index) : after i ≤ finalField := le_iSup after i

theorem final_real_surj : ∀ a : ℝ, ∃ z ∈ finalField, z.re = a := by
  intro a
  let i := enumeration.symm a
  have hi : enumeration i = a := enumeration.apply_symm_apply a
  by_cases hout : Outside (before i).toSubfield (enumeration i)
  · have h := selectPoint_spec ⟨before_good i,hout,before_small i⟩
    refine ⟨generators i, ?_, ?_⟩
    · apply after_le_final i
      exact IntermediateField.mem_adjoin_of_mem ℚ ⟨i,(show i ∈ Set.Iic i from Set.mem_Iic.mpr le_rfl),rfl⟩
    · rw [generator_eq,h.1,hi]
  · unfold Outside at hout
    push Not at hout
    obtain ⟨z,hz,hre⟩ := hout
    exact ⟨z, after_le_final i (before_le_after i hz),hre.trans hi⟩
end Kuba
