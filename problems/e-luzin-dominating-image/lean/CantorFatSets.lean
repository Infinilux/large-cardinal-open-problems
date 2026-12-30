import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! Actual Cantor space and fair product probability. Dense relatively
tiny open sets have closed nowhere dense complements of large measure. -/
namespace ELuzin
open Set Finset Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators
noncomputable section

abbrev Cantor := ℕ→Bool
abbrev Grid := ℕ→Cantor

def coin : Measure Bool := bernoulliMeasure true false ⟨1/2,by constructor <;> norm_num⟩
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

lemma coin_singleton_real (b : Bool) : coin.real {b}=1/2 := by
  cases b <;> simp [coin]; norm_num

lemma coin_singleton (b : Bool) : coin {b}=(2:ℝ≥0∞)⁻¹ := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).1
  change coin.real {b}=_
  rw [coin_singleton_real]
  norm_num

def μ : Measure Cantor := Measure.infinitePi fun _ : ℕ => coin
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

def ν : Measure Grid := Measure.infinitePi fun _ : ℕ => μ
instance : IsProbabilityMeasure ν := by unfold ν; infer_instance

def cyl (x : Cantor) (n : ℕ) : Set Cantor :=
  (↑(Finset.range n) : Set ℕ).pi fun i => {x i}

lemma mem_cyl {x y : Cantor} {n : ℕ} : y∈cyl x n ↔ ∀ i<n,y i=x i := by simp [cyl]
lemma self_mem_cyl (x : Cantor) (n : ℕ) : x∈cyl x n := by simp [mem_cyl]
lemma cyl_antitone (x : Cantor) : Antitone (cyl x) := by
  intro n m h y hy
  exact mem_cyl.2 fun i hi => mem_cyl.1 hy i (hi.trans_le h)

lemma cyl_eq_of_mem {x y : Cantor} {n : ℕ} (hy : y∈cyl x n) :
    cyl y n=cyl x n := by
  ext z
  simp only [mem_cyl]
  constructor
  · exact fun hz i hi => (hz i hi).trans (mem_cyl.1 hy i hi)
  · exact fun hz i hi => (hz i hi).trans (mem_cyl.1 hy i hi).symm

lemma cyl_open (x : Cantor) (n : ℕ) : IsOpen (cyl x n) :=
  isOpen_set_pi (Finset.range n).finite_toSet (fun _ _ => isOpen_discrete _)

lemma cyl_closed (x : Cantor) (n : ℕ) : IsClosed (cyl x n) :=
  isClosed_set_pi (fun _ _ => isClosed_singleton)

lemma cyl_basis {U : Set Cantor} (hU : IsOpen U) {x : Cantor} (hx : x∈U) :
    ∃ n,cyl x n⊆U := by
  obtain ⟨F,V,hV,hsub⟩ := isOpen_pi_iff.1 hU x hx
  obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range F
  refine ⟨n,fun y hy => hsub ?_⟩
  intro i hi
  have hii : i<n := Finset.mem_range.1 (hn hi)
  rw [mem_cyl.1 hy i hii]
  exact (hV i hi).2

lemma cyl_measure (x : Cantor) (n : ℕ) : μ (cyl x n)=((2:ℝ≥0∞)⁻¹)^n := by
  rw [μ,cyl,Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (x i))]
  simp [coin_singleton]

lemma μ_open_pos {O : Set Cantor} (ho : IsOpen O) (hne : O.Nonempty) : μ O≠0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨n,hn⟩ := cyl_basis ho hx
  intro he
  have h := measure_mono_null hn he
  rw [cyl_measure] at h
  exact pow_ne_zero _ (by norm_num) h

lemma μ_singleton_null (x : Cantor) : μ {x}=0 := by
  have hle (n : ℕ) : μ {x}≤((2:ℝ≥0∞)⁻¹)^n := by
    rw [← cyl_measure x n]
    exact measure_mono (Set.singleton_subset_iff.2 (self_mem_cyl _ _))
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (2:ℝ≥0∞)⁻¹ < 1)
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

def denseSeq : ℕ→Cantor := (TopologicalSpace.exists_dense_seq Cantor).choose
lemma denseSeq_dense : DenseRange denseSeq := (TopologicalSpace.exists_dense_seq Cantor).choose_spec

def tiny (n : ℕ) : Set Cantor := ⋃ j : ℕ,cyl (denseSeq j) (n+j+3)
def fat (n : ℕ) : Set Cantor := (tiny n)ᶜ

lemma tiny_open (n : ℕ) : IsOpen (tiny n) := isOpen_iUnion fun _ => cyl_open _ _
lemma tiny_dense (n : ℕ) : Dense (tiny n) :=
  denseSeq_dense.mono (by rintro _ ⟨j,rfl⟩; exact mem_iUnion.2 ⟨j,self_mem_cyl _ _⟩)
lemma fat_closed (n : ℕ) : IsClosed (fat n) := (tiny_open n).isClosed_compl

lemma tiny_measure (n : ℕ) : μ (tiny n) ≤ ((2:ℝ≥0∞)⁻¹)^(n+2) := by
  calc
    _ ≤ ∑' j : ℕ, μ (cyl (denseSeq j) (n+j+3)) := measure_iUnion_le _
    _ = ∑' j:ℕ, ((2:ℝ≥0∞)⁻¹)^(n+3) * ((2:ℝ≥0∞)⁻¹)^j := by
      apply tsum_congr
      intro j
      rw [cyl_measure,← pow_add]
      congr 1
      omega
    _ = ((2:ℝ≥0∞)⁻¹)^(n+3)*2 := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
    _ = _ := by
      rw [show n+3=(n+2)+1 by omega,pow_succ,mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one]

lemma tiny_budget : (∑' n : ℕ, μ (tiny n)) ≤ 1/2 := by
  calc
    _ ≤ ∑' n:ℕ, ((2:ℝ≥0∞)⁻¹)^(n+2) := tsum_le_tsum tiny_measure
    _ = ∑' n:ℕ, ((2:ℝ≥0∞)⁻¹)^2 * ((2:ℝ≥0∞)⁻¹)^n := by
      apply tsum_congr; intro n; rw [← pow_add,add_comm]
    _ = ((2:ℝ≥0∞)⁻¹)^2 * 2 := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
    _ = _ := by
      rw [pow_two,mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one]
      norm_num

lemma fat_nonempty (n : ℕ) : (fat n).Nonempty := by
  by_contra h
  have he : tiny n=univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    exact h ⟨x,hx⟩
  have hb := tiny_measure n
  rw [he,measure_univ] at hb
  exact (not_le_of_gt (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))) hb

#print axioms tiny_budget
#print axioms fat_nonempty
end
end ELuzin
