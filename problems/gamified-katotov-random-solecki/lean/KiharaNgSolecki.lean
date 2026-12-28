import KiharaNgRandom
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Topology.ClopenBox
import Mathlib.Topology.Order
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Measure.Continuity

namespace KiharaNg
open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal
open Classical

abbrev Cantor := ℕ → Bool

noncomputable def coinMeasure : Measure Bool := uniformOn univ
instance : IsProbabilityMeasure coinMeasure := by unfold coinMeasure; infer_instance
noncomputable def cantorMeasure : Measure Cantor := Measure.infinitePi (fun _ : ℕ => coinMeasure)
instance : IsProbabilityMeasure cantorMeasure := by unfold cantorMeasure; infer_instance

def bitCylinder (i : ℕ) (b : Bool) : Set Cantor := {x | x i=b}

theorem bitCylinder_clopen (i : ℕ) (b : Bool) : IsClopen (bitCylinder i b) :=
  (isClopen_discrete {b}).preimage (continuous_apply i)

theorem coin_singleton (b : Bool) : coinMeasure {b} = (1/2 : ℝ≥0∞) := by
  rw [coinMeasure,uniformOn_univ,Measure.count_singleton]
  norm_num

theorem bitCylinder_measure (i : ℕ) (b : Bool) :
    cantorMeasure (bitCylinder i b) = (1/2 : ℝ≥0∞) := by
  have map := Measure.infinitePi_map_eval (fun _ : ℕ => coinMeasure) i
  have h := congrArg (fun μ : Measure Bool => μ {b}) map
  change (cantorMeasure.map (fun x => x i)) {b} = _ at h
  rwa [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton b),coin_singleton] at h

theorem twoBit_measure {i j : ℕ} (hne : i≠j) (a b : Bool) :
    cantorMeasure (bitCylinder i a ∩ bitCylinder j b) = (1/4 : ℝ≥0∞) := by
  let t := fun n : ℕ => if n=i then ({a} : Set Bool) else {b}
  have eq : bitCylinder i a ∩ bitCylinder j b = (({i,j} : Finset ℕ) : Set ℕ).pi t := by
    ext x
    simp [bitCylinder,t,hne.symm]
  rw [eq,cantorMeasure,Measure.infinitePi_pi _ (fun n _ => MeasurableSet.of_discrete)]
  simp [t,hne,hne.symm,coin_singleton]
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)]
  norm_num [ENNReal.toReal_mul]

def diffBits (i j : ℕ) : Set Cantor :=
  bitCylinder i true ∩ bitCylinder j false ∪ bitCylinder i false ∩ bitCylinder j true

theorem diffBits_clopen (i j : ℕ) : IsClopen (diffBits i j) :=
  ((bitCylinder_clopen _ _).inter (bitCylinder_clopen _ _)).union
    ((bitCylinder_clopen _ _).inter (bitCylinder_clopen _ _))

theorem diffBits_measure {i j : ℕ} (hne : i≠j) :
    cantorMeasure (diffBits i j) = (1/2 : ℝ≥0∞) := by
  have dis : Disjoint (bitCylinder i true ∩ bitCylinder j false)
      (bitCylinder i false ∩ bitCylinder j true) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact Bool.noConfusion (hx.1.symm.trans hy.1)
  rw [diffBits,measure_union dis ((bitCylinder_clopen _ _).inter (bitCylinder_clopen _ _)).1.measurableSet,
    twoBit_measure hne,twoBit_measure hne]
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
  norm_num [ENNReal.toReal_add]

/-- Solecki's actual base of exactly half-measure clopen sets of Cantor space. -/
def Omega := {U : Clopens Cantor // cantorMeasure (U : Set Cantor) = (1/2 : ℝ≥0∞)}

def Omega.mem (U : Omega) (x : Cantor) : Prop := x ∈ U.val

instance : Membership Cantor Omega := ⟨fun U x => U.mem x⟩

theorem omega_meas (U : Omega) : MeasurableSet (U.val : Set Cantor) :=
  U.val.2.1.measurableSet

theorem omega_half (U : Omega) : cantorMeasure (U.val : Set Cantor) = (1/2 : ℝ≥0∞) := U.prop

noncomputable def omegaBit (i : ℕ) : Omega :=
  ⟨⟨bitCylinder i true,bitCylinder_clopen i true⟩,bitCylinder_measure i true⟩

instance : Nonempty Omega := ⟨omegaBit 0⟩

instance : Countable Omega := by
  have : Countable (Clopens Cantor) := Clopens.countable_iff_secondCountable.mpr inferInstance
  unfold Omega
  infer_instance

theorem omegaBit_injective : Function.Injective omegaBit := by
  intro i j h
  by_contra hne
  let x : Cantor := fun n => decide (n=i)
  have hi : x∈omegaBit i := by simp [Membership.mem,Omega.mem,omegaBit,bitCylinder,x]
  have hj : x∈omegaBit j := h ▸ hi
  simp [Membership.mem,Omega.mem,omegaBit,bitCylinder,x,Ne.symm hne] at hj

instance : Infinite Omega := Infinite.of_injective omegaBit omegaBit_injective

/-- No finite point set meets all half-measure clopens. Two columns of
its finite Boolean truth table coincide; the clopen XOR of those
coordinates misses every point and has precisely half the product mass. -/
theorem omega_avoids_finite (F : Finset Cantor) : ∃ U : Omega, ∀ x∈F, x∉U := by
  classical
  let pattern : ℕ → (↥F → Bool) := fun n x => x.val n
  have hnot : ¬ Function.Injective pattern := fun h => by
    have : Infinite (↥F → Bool) := Infinite.of_injective pattern h
    exact (not_finite (↥F → Bool))
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hnot
  let U : Omega := ⟨⟨diffBits i j,diffBits_clopen i j⟩,diffBits_measure hne⟩
  refine ⟨U,?_⟩
  intro x hx hU
  have eq : x i=x j := congrFun hij ⟨x,hx⟩
  change (x i=true ∧ x j=false) ∨ (x i=false ∧ x j=true) at hU
  rcases hU with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact Bool.noConfusion (hi.symm.trans (eq.trans hj))
  · exact Bool.noConfusion (hi.symm.trans (eq.trans hj))

def SoleckiSmall (A : Set Omega) : Prop :=
  ∃ F : Finset Cantor, ∀ U∈A, ∃ x∈F, x∈U

noncomputable def soleckiIdeal : IdealOn Omega where
  small := SoleckiSmall
  finite := by
    intro A hA
    classical
    have nonemptyU (U : Omega) : (U.val : Set Cantor).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have he := omega_half U
      rw [h,measure_empty] at he
      have hn : (1/2 : ℝ≥0∞) ≠ 0 := by simp
      exact hn he.symm
    let F := hA.toFinset.image (fun U => (nonemptyU U).choose)
    refine ⟨F,?_⟩
    intro U hU
    exact ⟨_,Finset.mem_image.mpr ⟨U,by simpa using hU,rfl⟩,(nonemptyU U).choose_spec⟩
  mono := by
    intro A B hAB hB
    obtain ⟨F,hF⟩ := hB
    exact ⟨F,fun U hU => hF U (hAB hU)⟩
  union := by
    classical
    rintro A B ⟨F,hF⟩ ⟨K,hK⟩
    refine ⟨F∪K,?_⟩
    intro U hU
    rcases hU with hU|hU
    · obtain ⟨x,hx,hxU⟩ := hF U hU
      exact ⟨x,Finset.mem_union_left _ hx,hxU⟩
    · obtain ⟨x,hx,hxU⟩ := hK U hU
      exact ⟨x,Finset.mem_union_right _ hx,hxU⟩
  proper := by
    rintro ⟨F,hF⟩
    obtain ⟨U,hU⟩ := omega_avoids_finite F
    obtain ⟨x,hx,hxU⟩ := hF U (Set.mem_univ _)
    exact hU x hx hxU

end KiharaNg
