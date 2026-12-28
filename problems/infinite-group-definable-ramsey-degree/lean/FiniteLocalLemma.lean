import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! Finite asymmetric local lemma, in real-valued probabilities.
The proof never divides by a possibly-zero probability; the joint
independence hypothesis concerns an event and all its nonneighbors. -/
namespace InfiniteGroupRamsey
open Set Finset MeasureTheory
open scoped BigOperators
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (A : I → Set Ω)

def good (S : Finset I) : Set Ω := {z | ∀ i ∈ S, z ∉ A i}

omit [MeasurableSpace Ω] [DecidableEq I] in
@[simp] lemma good_empty : good A ∅ = univ := by ext; simp [good]
omit [MeasurableSpace Ω] in
lemma good_insert (i : I) (S : Finset I) : good A (insert i S) = good A S \ A i := by
  ext z
  simp only [good,Set.mem_ofPred_eq,Finset.mem_insert,Set.mem_sdiff]
  grind

omit [MeasurableSpace Ω] [DecidableEq I] in
lemma good_mono {S T : Finset I} (h : S⊆T) : good A T ⊆ good A S :=
  fun _ a i hi => a i (h hi)

omit [MeasurableSpace Ω] in
lemma good_union (S T : Finset I) : good A (S∪T)=good A S∩good A T := by
  ext z
  simp only [good,Set.mem_ofPred_eq,Finset.mem_union,Set.mem_inter_iff]
  grind

lemma good_measurable (hA : ∀ i, MeasurableSet (A i)) (S : Finset I) :
    MeasurableSet (good A S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => exact good_insert A i S ▸ ih.diff (hA i)

lemma good_step (hA : ∀ i, MeasurableSet (A i))
    {i : I} {S : Finset I} {w : ℝ}
    (h : μ.real (A i ∩ good A S) ≤ w * μ.real (good A S)) :
    (1-w)*μ.real (good A S) ≤ μ.real (good A (insert i S)) := by
  rw [good_insert]
  have hsum := measureReal_inter_add_sdiff (μ:=μ) (s:=good A S) (hA i)
  rw [inter_comm] at hsum
  linarith

/-- A chain of one-event estimates multiplies, even when a denominator
would vanish. -/
lemma chain_bound (hA : ∀ i, MeasurableSet (A i)) (w : I→ℝ)
    (hw : ∀ i, w i≤1) (B C : Finset I) (hdis : Disjoint B C)
    (hb : ∀ i∈B, ∀ D⊆B, i∉D →
      μ.real (A i ∩ good A (D∪C)) ≤ w i * μ.real (good A (D∪C))) :
    (∏ i∈B, (1-w i))*μ.real (good A C) ≤ μ.real (good A (B∪C)) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    have hd := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hdis
    have hsmall := ih hd (fun j hj D hD hjD => hb j (Finset.mem_insert_of_mem hj) D
      (hD.trans (Finset.subset_insert _ _)) hjD)
    have hstep := good_step μ A hA (hb i (Finset.mem_insert_self _ _) B
      (Finset.subset_insert _ _) hi)
    rw [Finset.prod_insert hi,Finset.insert_union]
    exact (by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsmall (sub_nonneg.mpr (hw i))).trans hstep)

lemma prod_complement_mono (w : I→ℝ) (hw : ∀ i, 0≤w i ∧ w i≤1)
    {B N : Finset I} (h : B⊆N) :
    ∏ i∈N, (1-w i) ≤ ∏ i∈B, (1-w i) := by
  classical
  have hs := Finset.prod_sdiff h (f:=fun i => 1-w i)
  have hprod : (∏ i ∈ N\B, (1-w i))≤1 :=
    by
      calc
        _ ≤ ∏ i ∈ N\B, (1:ℝ) := Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hw i).2) (fun i _ => by linarith [(hw i).1])
        _ = 1 := by simp
  have hb : 0≤∏ i∈B, (1-w i) := Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hw i).2
  rw [← hs]
  exact (mul_le_mul_of_nonneg_right hprod hb).trans (by simp)

theorem local_lemma_estimate (hA : ∀ i, MeasurableSet (A i))
    (N : I → Finset I) (w : I → ℝ)
    (hw : ∀ i, 0 < w i ∧ w i < 1)
    (hprob : ∀ i, μ.real (A i) ≤ w i * ∏ j∈N i, (1-w j))
    (hind : ∀ i (S : Finset I), i∉S → Disjoint S (N i) →
      μ.real (A i ∩ good A S) = μ.real (A i) * μ.real (good A S)) :
    ∀ (S : Finset I) (i : I), i∉S →
      μ.real (A i ∩ good A S) ≤ w i * μ.real (good A S) := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro i hi
    let B := S∩N i
    let C := S\N i
    have hBS : B⊆S := Finset.inter_subset_left
    have hCS : C⊆S := Finset.sdiff_subset
    have hBN : B⊆N i := Finset.inter_subset_right
    have hdis : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro j hjB hjC
      exact (Finset.mem_sdiff.1 hjC).2 (Finset.mem_inter.1 hjB).2
    have hsplit : B∪C=S := by
      ext j
      simp only [B,C,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
      grind
    have hCdis : Disjoint C (N i) := Finset.sdiff_disjoint
    have hCind := hind i C (fun h => hi (hCS h)) hCdis
    have hprod := prod_complement_mono w (fun j => ⟨(hw j).1.le,(hw j).2.le⟩) hBN
    have hCbound : μ.real (good A C)*(∏ j∈B, (1-w j)) ≤ μ.real (good A S) := by
      rw [mul_comm]
      rw [← hsplit]
      apply chain_bound μ A hA w (fun j => (hw j).2.le) B C hdis
      intro j hj D hD hjD
      have hh : D∪C ⊂ S := by
        apply Finset.ssubset_iff_subset_ne.2 ⟨?_,?_⟩
        · exact Finset.union_subset (hD.trans hBS) hCS
        · intro he
          have hjU : j∈D∪C := he.symm ▸ hBS hj
          rcases Finset.mem_union.1 hjU with hd|hc
          · exact hjD hd
          · exact (Finset.disjoint_left.1 hdis) hj hc
      exact ih (D∪C) hh j (fun hjU => (Finset.mem_union.1 hjU).elim hjD
        (fun hc => (Finset.disjoint_left.1 hdis) hj hc))
    have hsub : A i ∩ good A S ⊆ A i ∩ good A C :=
      fun _ hz => ⟨hz.1,good_mono A hCS hz.2⟩
    calc
      μ.real (A i ∩ good A S) ≤ μ.real (A i∩good A C) := measureReal_mono hsub
      _ = μ.real (A i)*μ.real (good A C) := hCind
      _ ≤ (w i * ∏ j∈N i, (1-w j))*μ.real (good A C) :=
        mul_le_mul_of_nonneg_right (hprob i) measureReal_nonneg
      _ ≤ (w i * ∏ j∈B, (1-w j))*μ.real (good A C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (hw i).1.le) measureReal_nonneg
      _ = w i*(μ.real (good A C)*(∏ j∈B, (1-w j))) := by ring
      _ ≤ w i * μ.real (good A S) := mul_le_mul_of_nonneg_left hCbound (hw i).1.le

theorem finite_asymmetric_local_lemma (hA : ∀ i, MeasurableSet (A i))
    (N : I→Finset I) (w : I→ℝ) (hw : ∀ i, 0<w i ∧ w i<1)
    (hprob : ∀ i, μ.real (A i) ≤ w i * ∏ j∈N i, (1-w j))
    (hind : ∀ i (S : Finset I), i∉S → Disjoint S (N i) →
      μ.real (A i ∩ good A S)=μ.real (A i)*μ.real (good A S)) :
    ∀ S : Finset I, 0 < μ.real (good A S) := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    exact (mul_pos (sub_pos.mpr (hw i).2) ih).trans_le
      (good_step μ A hA (local_lemma_estimate μ A hA N w hw hprob hind S i hi))

#print axioms finite_asymmetric_local_lemma
end
end InfiniteGroupRamsey
