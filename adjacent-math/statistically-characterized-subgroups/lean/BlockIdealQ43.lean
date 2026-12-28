import BlockIdeal
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Constructions.Pi

open Set MeasureTheory Filter
open scoped BigOperators Classical Uniformity
namespace CompactIdealCounterexample
noncomputable section

/-- The underlying index set is presented as natural numbers, using the
bijection enumerating the nonzero finite block functionals. -/
def IdealNat (S : Set ℕ) : Prop := Small (enumerate '' S)

def trueSet (x : ℕ → Bool) : Set ℕ := {n | x n = true}

def Codes (I : Set ℕ → Prop) : Set (ℕ → Bool) := {x | I (trueSet x)}

theorem image_enum (T : Set Index) : enumerate '' (enumerate ⁻¹' T) = T :=
  Set.image_preimage_eq T enumerate.surjective

theorem enum_mem_image_iff {j : Index} {S : Set ℕ} : j ∈ enumerate '' S ↔ enumerate.symm j ∈ S := by
  constructor
  · rintro ⟨n,hn,rfl⟩; simpa using hn
  · intro h; exact ⟨enumerate.symm j,h,enumerate.apply_symm_apply j⟩

theorem nat_ideal_subset {S T : Set ℕ} (h : S ⊆ T) (hT : IdealNat T) : IdealNat S :=
  small_subset (Set.image_mono h) hT

theorem nat_ideal_union {S T : Set ℕ} (hS : IdealNat S) (hT : IdealNat T) : IdealNat (S ∪ T) := by
  unfold IdealNat at *
  rw [Set.image_union]
  exact small_union hS hT

theorem nat_ideal_finite {S : Set ℕ} (h : S.Finite) : IdealNat S := small_finite (h.image _)

theorem nat_ideal_proper : ¬IdealNat Set.univ := by
  unfold IdealNat
  rw [Set.image_univ,enumerate.range_eq_univ]
  exact not_small_univ

theorem nat_ideal_p (S : ℕ → Set ℕ) (h : ∀ i, IdealNat (S i)) :
    ∃ T : Set ℕ, IdealNat T ∧ ∀ i, (S i \ T).Finite := by
  obtain ⟨T,hT,ha⟩ := small_p_ideal (fun i => enumerate '' S i) h
  refine ⟨enumerate ⁻¹' T,by simpa only [IdealNat,image_enum] using hT,?_⟩
  intro i
  apply ((ha i).preimage (f := enumerate) (enumerate.injective.injOn)).subset
  intro n hn
  exact ⟨⟨n,hn.1,rfl⟩,hn.2⟩

/-- A block cover is a Borel finite-coordinate test on the binary code. -/
theorem cover_code_measurable (k : ℕ) (w : Finset (V k)) :
    MeasurableSet {x : ℕ → Bool | Covers (enumerate '' trueSet x) k w} := by
  have h : {x : ℕ → Bool | Covers (enumerate '' trueSet x) k w} =
      ⋂ f : B k, {x | x (enumerate.symm ⟨k,f⟩) = true → ∃ v ∈ w, dot f.val v ≠ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Covers,enum_mem_image_iff,trueSet]
  rw [h]
  apply MeasurableSet.iInter
  intro f
  by_cases hc : ∃ v ∈ w, dot f.val v ≠ 0
  · simpa only [hc,implies_true,Set.ofPred_true] using (MeasurableSet.univ : MeasurableSet (Set.univ : Set (ℕ → Bool)))
  · have he : {x : ℕ → Bool | x (enumerate.symm ⟨k,f⟩) = true → ∃ v ∈ w, dot f.val v ≠ 0} =
        (fun x : ℕ → Bool => x (enumerate.symm ⟨k,f⟩)) ⁻¹' {false} := by
      ext x
      simp [hc]
    rw [he]
    exact (measurableSet_singleton false).preimage (measurable_pi_apply _)

theorem ideal_code_borel : MeasurableSet (Codes IdealNat) := by
  have h : Codes IdealNat =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k : {k : ℕ // N ≤ k}, ⋃ w : Finset (V k.val),
      {x | (m+1)*w.card ≤ k.val+1 ∧ Covers (enumerate '' trueSet x) k.val w} := by
    ext x
    simp only [Codes,IdealNat,Small,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion,Subtype.forall]
  rw [h]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro w
  by_cases hw : (m+1)*w.card ≤ k.val+1
  · simpa only [hw,true_and] using cover_code_measurable k.val w
  · simp [hw]

theorem ideal_code_analytic : AnalyticSet (Codes IdealNat) := by
  let _ : CompleteSpace Bool := inferInstance
  let _ : (𝓤 Bool).IsCountablyGenerated := by
    change (Filter.principal SetRel.id).IsCountablyGenerated
    infer_instance
  let _ : TopologicalSpace.IsCompletelyMetrizableSpace Bool := inferInstance
  let _ : PolishSpace (ℕ → Bool) := inferInstance
  exact ideal_code_borel.analyticSet

/-- A proper admissible analytic P-ideal on the natural numbers, with
its descriptive-set-theoretic complexity taken in the native Cantor cube. -/
def ProperAnalyticPIdeal (I : Set ℕ → Prop) : Prop :=
  (∀ A : Set ℕ, A.Finite → I A) ∧
  (∀ {A B : Set ℕ}, A ⊆ B → I B → I A) ∧
  (∀ {A B : Set ℕ}, I A → I B → I (A ∪ B)) ∧ ¬I Set.univ ∧
  (∀ A : ℕ → Set ℕ, (∀ n, I (A n)) → ∃ B : Set ℕ, I B ∧ ∀ n, (A n \ B).Finite) ∧
  AnalyticSet (Codes I)

theorem actual_proper_analytic_p_ideal : ProperAnalyticPIdeal IdealNat :=
  ⟨fun _ => nat_ideal_finite,fun h => nat_ideal_subset h,fun h => nat_ideal_union h,
   nat_ideal_proper,nat_ideal_p,ideal_code_analytic⟩

def u (n : ℕ) : G →+ UnitAddCircle := character (enumerate n)

theorem u_continuous (n : ℕ) : Continuous (u n : G → UnitAddCircle) := character_continuous _

theorem u_nonzero (n : ℕ) : u n ≠ 0 := by
  intro h
  obtain ⟨x,hx⟩ := character_nontrivial (enumerate n)
  exact hx (by change u n x = 0; rw [h]; rfl)

theorem all_points_ideal_converge (x : G) (ε : ℝ) (h : 0 < ε) : IdealNat {n | ε ≤ ‖u n x‖} := by
  have he : {n | ε ≤ ‖u n x‖} = enumerate ⁻¹' {j | ε ≤ ‖character j x‖} := rfl
  rw [he,IdealNat,image_enum]
  exact small_bad_set x ε h

theorem support_not_ideal : ¬IdealNat {n | u n ≠ 0} := by
  have he : {n | u n ≠ 0} = Set.univ := Set.eq_univ_of_forall u_nonzero
  rw [he]
  exact nat_ideal_proper

/-- Full negative answer to Zhong–Tang–Zhao, Question 4.3.
A compact Hausdorff abelian topological group, actual circle-valued
continuous characters, and a proper analytic P-ideal are constructed.
Every point is a point of ideal convergence although the nonzero-character
support is not in the ideal. This refutes the proposed equivalence. -/
theorem question43_counterexample :
    CompactSpace G ∧ T2Space G ∧ IsTopologicalAddGroup G ∧ ProperAnalyticPIdeal IdealNat ∧
    (∀ n, Continuous (u n : G → UnitAddCircle)) ∧
    (∀ x : G, ∀ ε : ℝ, 0 < ε → IdealNat {n | ε ≤ ‖u n x‖}) ∧
    ¬IdealNat {n | u n ≠ 0} :=
  ⟨inferInstance,inferInstance,inferInstance,actual_proper_analytic_p_ideal,
    u_continuous,all_points_ideal_converge,support_not_ideal⟩

#print axioms ideal_code_borel
#print axioms ideal_code_analytic
#print axioms actual_proper_analytic_p_ideal
#print axioms question43_counterexample
end
end CompactIdealCounterexample
