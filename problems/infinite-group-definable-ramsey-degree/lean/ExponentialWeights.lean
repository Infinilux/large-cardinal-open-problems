import MatchingBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exponential local-lemma weights and a uniformly summable family budget. -/
namespace InfiniteGroupRamsey
open Set Finset Function Filter
open scoped BigOperators Topology
noncomputable section

def weight (n : ℕ) : ℝ := Real.exp (-(n:ℝ)/24)

lemma weight_pos (n : ℕ) : 0<weight n := Real.exp_pos _
lemma weight_lt_one {n : ℕ} (hn : 0<n) : weight n<1 :=
  Real.exp_lt_one_iff.2 (by
    have h : (0:ℝ)<n := by exact_mod_cast hn
    linarith)

lemma weight_limit : Tendsto (fun n : ℕ => (n:ℝ)*weight n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/24) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply h.congr
  intro n
  simp only [Function.comp_apply,Real.rpow_one,weight]
  congr 1
  ring_nf

lemma size_exists (i : ℕ) : ∃ n : ℕ, 0<n ∧ weight n≤1/2 ∧
    (n:ℝ)*weight n≤(1/384:ℝ)*(1/2)^i := by
  have hpos : (0:ℝ)<(1/384:ℝ)*(1/2)^i := by positivity
  have hsmall := weight_limit.eventually (Iio_mem_nhds hpos)
  obtain ⟨n,hn1,hn2⟩ := ((eventually_ge_atTop (1:ℕ)).and hsmall).exists
  refine ⟨n,by omega,?_,hn2.le⟩
  have hhalf : (1/384:ℝ)*(1/2)^i≤1/2 := by
    have hp : (1/2:ℝ)^i≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hnR : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn1
  exact (by
    calc weight n = 1*weight n := (one_mul _).symm
         _ ≤ (n:ℝ)*weight n := mul_le_mul_of_nonneg_right hnR (weight_pos n).le
         _ ≤ _ := hn2.le.trans hhalf)

def sizes (i : ℕ) : ℕ := (size_exists i).choose
lemma sizes_pos (i : ℕ) : 0<sizes i := (size_exists i).choose_spec.1
lemma sizes_half (i : ℕ) : weight (sizes i)≤1/2 := (size_exists i).choose_spec.2.1
lemma sizes_small (i : ℕ) : (sizes i:ℝ)*weight (sizes i)≤(1/384:ℝ)*(1/2)^i :=
  (size_exists i).choose_spec.2.2

lemma sizes_sum_bound (J : Finset ℕ) :
    ∑ j∈J, (sizes j:ℝ)*weight (sizes j) ≤ 1/192 := by
  calc
    _ ≤ ∑ j∈J, (1/384:ℝ)*(1/2)^j := Finset.sum_le_sum fun j _ => sizes_small j
    _ = (1/384:ℝ)*(∑ j∈J,(1/2)^j) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1/384:ℝ)*(∑' j:ℕ,(1/2:ℝ)^j) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).sum_le_tsum
        _ (fun _ _ => by positivity)
    _ = 1/192 := by rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)]; norm_num

lemma exp_neg_twice_le_one_sub {x : ℝ} (hx : 0≤x) (hh : x≤1/2) :
    Real.exp (-2*x) ≤ 1-x := by
  have hp : 0<1-x := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hp
  have hm := (div_le_iff₀ hp).2 (show x≤2*x*(1-x) by nlinarith)
  have he : 1-(1-x)⁻¹= -(x/(1-x)) := by field_simp; ring
  rw [he] at hlog
  rw [← Real.exp_log hp]
  exact Real.exp_le_exp.2 (by linarith)

lemma neighbor_product {I : Type*} (S : Finset I) (w : I→ℝ)
    (hw : ∀ i∈S,0≤w i ∧ w i≤1/2) :
    Real.exp (-2 * ∑ j∈S,w j) ≤ ∏ j∈S, (1-w j) := by
  rw [Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun i hi => exp_neg_twice_le_one_sub (hw i hi).1 (hw i hi).2)

lemma local_weight_budget {I : Type*} (S : Finset I) (j : I→ℕ) (i : ℕ)
    (hcount : ∀ k, (S.filter (fun q => j q=k)).card ≤ 4*sizes i*sizes k) :
    ∑ q∈S, weight (sizes (j q)) ≤ (sizes i:ℝ)/48 := by
  classical
  let J := S.image j
  have hsum : ∑ q∈S, weight (sizes (j q)) =
      ∑ k∈J, (S.filter (fun q => j q=k)).card * weight (sizes k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (show (↑S : Set I).MapsTo j ↑J from
      fun q hq => Finset.mem_image_of_mem _ hq) (fun q => weight (sizes (j q)))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have he : ∀ q∈S.filter (fun q => j q=k), weight (sizes (j q))=weight (sizes k) := by
      intro q hq
      rw [(Finset.mem_filter.1 hq).2]
    simp [Finset.sum_congr rfl he]
  rw [hsum]
  calc
    _ ≤ ∑ k∈J, (4*(sizes i:ℝ)*(sizes k:ℝ))*weight (sizes k) := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_right _ (weight_pos _).le
      exact_mod_cast hcount k
    _ = (4*(sizes i:ℝ))*∑ k∈J, (sizes k:ℝ)*weight (sizes k) := by
      rw [Finset.mul_sum]; congr 1; funext; ring
    _ ≤ (4*(sizes i:ℝ))*(1/192) := mul_le_mul_of_nonneg_left (sizes_sum_bound J) (by positivity)
    _ = (sizes i:ℝ)/48 := by ring

lemma lll_weight_condition {I : Type*} (S : Finset I) (j : I→ℕ) (i : ℕ)
    (hcount : ∀ k, (S.filter (fun q => j q=k)).card ≤ 4*sizes i*sizes k) :
    Real.exp (-(sizes i:ℝ)/12) ≤ weight (sizes i) * ∏ q∈S, (1-weight (sizes (j q))) := by
  have hB := local_weight_budget S j i hcount
  have hp := neighbor_product S (fun q => weight (sizes (j q)))
    (fun q _ => ⟨(weight_pos _).le,sizes_half _⟩)
  have he : weight (sizes i)≤Real.exp (-2 * ∑ q∈S,weight (sizes (j q))) :=
    Real.exp_le_exp.2 (by linarith)
  calc
    _ = weight (sizes i) * weight (sizes i) := by unfold weight; rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (he.trans hp) (weight_pos _).le

#print axioms sizes_sum_bound
#print axioms lll_weight_condition
end
end InfiniteGroupRamsey
