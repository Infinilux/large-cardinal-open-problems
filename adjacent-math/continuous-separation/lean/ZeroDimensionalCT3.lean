import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Algebra.Order.Archimedean

open Set Topology
open scoped Classical

namespace ContinuousSeparation.ZeroDimensional

attribute [local instance] TopologicalSpace.vietoris

/-- Nonempty closed sets with the subspace topology from the actual powerset Vietoris topology. -/
def ClosedStar (X : Type*) [TopologicalSpace X] :=
  {F : Set X // IsClosed F ∧ F.Nonempty}

instance (X : Type*) [TopologicalSpace X] : TopologicalSpace (ClosedStar X) :=
  inferInstanceAs (TopologicalSpace {F : Set X // IsClosed F ∧ F.Nonempty})

/-- Domain of the point–closed-set separation map. -/
def PointClosed (X : Type*) [TopologicalSpace X] :=
  {p : X × ClosedStar X // p.1 ∉ p.2.1}

instance (X : Type*) [TopologicalSpace X] : TopologicalSpace (PointClosed X) :=
  inferInstanceAs (TopologicalSpace {p : X × ClosedStar X // p.1 ∉ p.2.1})

/-- CT₃ in the sense of continuous closed-cover separation, not ordinary regularity. -/
def CT3 (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : PointClosed X → ClosedStar X × ClosedStar X,
    Continuous f ∧ ∀ p, p.1.1 ∉ (f p).1.1 ∧
      Disjoint p.1.2.1 (f p).2.1 ∧ (f p).1.1 ∪ (f p).2.1 = univ

variable {X : Type*} [TopologicalSpace X]

private def good (C : Set X) : Set (PointClosed X) :=
  {p | p.1.1 ∈ C ∧ p.1.2.1 ⊆ Cᶜ}

private theorem clopen_good {C : Set X} (hC : IsClopen C) : IsClopen (good C) := by
  have ha : Continuous (fun p : PointClosed X => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hb : Continuous (fun p : PointClosed X => p.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact (hC.preimage ha).inter
    ((show IsClopen (powerset Cᶜ) from
      ⟨hC.isOpen.isClosed_compl.powerset_vietoris, hC.isClosed.isOpen_compl.powerset_vietoris⟩).preimage hb)

private theorem firstEq {D : Type*} (O : ℕ → Set D) (cover : ∀ p, ∃ n, p ∈ O n)
    (p : D) (n : ℕ) :
    Nat.find (cover p) = n ↔ p ∈ O n ∧ ∀ m < n, p ∉ O m := by
  classical
  constructor
  · intro h
    subst n
    exact ⟨Nat.find_spec (cover p), fun _ hm => Nat.find_min (cover p) hm⟩
  · rintro ⟨hm, hmin⟩
    apply le_antisymm (Nat.find_min' _ hm)
    by_contra! H
    have hfind : p ∈ O (Nat.find (cover p)) := Nat.find_spec (cover p)
    exact hmin _ H hfind

private noncomputable def partition (C : Set X) (hc : IsClopen C) (p : PointClosed X)
    (h : p ∈ good C) : ClosedStar X × ClosedStar X :=
  (⟨Cᶜ, hc.isOpen.isClosed_compl, p.1.2.2.2.mono h.2⟩,
    ⟨C, hc.isClosed, ⟨p.1.1, h.1⟩⟩)

/-- A countable family of clopen sets that separates each point from each closed set gives CT₃. -/
theorem ct3_of_sequence (C : ℕ → Set X) (hc : ∀ n, IsClopen (C n))
    (cover : ∀ p : PointClosed X, ∃ n, p ∈ good (C n)) : CT3 X := by
  classical
  let O : ℕ → Set (PointClosed X) := fun n => good (C n)
  let k (p : PointClosed X) : ℕ := Nat.find (cover p)
  let f (p : PointClosed X) : ClosedStar X × ClosedStar X :=
    partition (C (k p)) (hc (k p)) p (Nat.find_spec (cover p))
  have hk (p : PointClosed X) : p ∈ O (k p) := Nat.find_spec (cover p)
  refine ⟨f, ?_, ?_⟩
  · rw [continuous_def]
    intro V hV
    rw [isOpen_iff_mem_nhds]
    intro p hp
    let D := O (k p) ∩ ⋂ m : Fin (k p), (O m)ᶜ
    have hreg (z : PointClosed X) : z ∈ D ↔ k z = k p := by
      change z ∈ O (k p) ∩ (⋂ m : Fin (k p), (O m)ᶜ) ↔ Nat.find (cover z) = k p
      rw [firstEq O cover z (k p)]
      simp only [mem_inter_iff, mem_iInter, mem_compl_iff]
      exact and_congr_right' ⟨fun h m hm => h ⟨m, hm⟩,
        fun h m => h m m.isLt⟩
    have hopen : IsOpen D :=
      (clopen_good (hc (k p))).isOpen.inter
        (isOpen_iInter_of_finite fun m => (clopen_good (hc m)).isClosed.isOpen_compl)
    refine Filter.mem_of_superset (hopen.mem_nhds ((hreg p).2 rfl)) (fun z hz => ?_)
    have e := (hreg z).1 hz
    have he : f z = f p := by
      apply Prod.ext <;> apply Subtype.ext <;> simp only [f, partition, e]
    change f p ∈ V at hp
    change f z ∈ V
    rwa [he]
  · intro p
    exact ⟨notMem_compl_iff.mpr (hk p).1,
      Set.disjoint_left.mpr (fun _ hz hC => (hk p).2 hz hC), compl_union_self _⟩

/-- Main theorem: every second countable zero-dimensional space has CT₃.
The T₁ hypothesis in the paper may be included, but is not used. -/
theorem ct3_of_secondCountable_zeroDimensional [SecondCountableTopology X]
    [ZeroDimensionalSpace X] : CT3 X := by
  obtain ⟨S, hS, hSc, hSb⟩ :=
    (isTopologicalBasis_isClopen (X := X)).exists_countable
  obtain ⟨C, hC⟩ := (countable_insert.mpr hSc : (insert (∅ : Set X) S).Countable).exists_eq_range
    ⟨∅, mem_insert _ _⟩
  refine ct3_of_sequence C (fun n => ?_) (fun p => ?_)
  · have hn : C n ∈ insert (∅ : Set X) S := hC ▸ mem_range_self n
    rcases mem_insert_iff.mp hn with h | h
    · rw [h]; exact isClopen_empty
    · exact hS h
  · have hv : p.1.1 ∈ (p.1.2.1 : Set X)ᶜ := p.2
    obtain ⟨U, hUS, hpU, hUF⟩ :=
      hSb.exists_subset_of_mem_open hv p.1.2.2.1.isOpen_compl
    have hu : U ∈ range C := hC ▸ mem_insert_of_mem _ hUS
    obtain ⟨n, hn⟩ := hu
    refine ⟨n, ?_⟩
    rw [good, mem_ofPred_eq, hn]
    exact ⟨hpU, fun _ hz hU => hUF hU hz⟩

/-- Any real subspace with dense complement is zero-dimensional: intervals can be
cut at two points of the complement. -/
theorem zeroDimensional_real_subspace {S : Set ℝ} (hS : Dense Sᶜ) :
    ZeroDimensionalSpace S := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · exact fun _ h => IsClopen.isOpen h
  · intro x U hx hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hV x.val hx
    have h₁ : (Ioo (x.val - ε) x.val).Nonempty :=
      nonempty_Ioo.mpr (sub_lt_self _ hε)
    have h₂ : (Ioo x.val (x.val + ε)).Nonempty :=
      nonempty_Ioo.mpr (lt_add_of_pos_right _ hε)
    obtain ⟨a, ha, haS⟩ := hS.inter_open_nonempty _ isOpen_Ioo h₁
    obtain ⟨b, hb', hbS⟩ := hS.inter_open_nonempty _ isOpen_Ioo h₂
    let W := (Subtype.val : S → ℝ) ⁻¹' Ioo a b
    have hWeq : W = (Subtype.val : S → ℝ) ⁻¹' Icc a b := by
      ext z
      change a < z.val ∧ z.val < b ↔ a ≤ z.val ∧ z.val ≤ b
      have haz : a ≠ z.val := fun e => haS (e.symm ▸ z.property)
      have hzb : z.val ≠ b := fun e => hbS (e ▸ z.property)
      exact ⟨fun h => ⟨h.1.le, h.2.le⟩,
        fun h => ⟨lt_of_le_of_ne h.1 haz, lt_of_le_of_ne h.2 hzb⟩⟩
    have hWclosed : IsClosed W := by
      rw [hWeq]
      exact isClosed_Icc.preimage continuous_subtype_val
    refine ⟨W, ⟨hWclosed, isOpen_Ioo.preimage continuous_subtype_val⟩, ⟨ha.2, hb'.1⟩, ?_⟩
    intro y hy
    apply hb
    change a < y.val ∧ y.val < b at hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ha.1, hb'.2, hy.1, hy.2]

/-- In fact any subspace of the real line of empty interior satisfies CT₃. -/
theorem ct3_real_subspace_of_empty_interior {S : Set ℝ} (hS : interior S = ∅) : CT3 S := by
  let _ := zeroDimensional_real_subspace (interior_eq_empty_iff_dense_compl.mp hS)
  exact ct3_of_secondCountable_zeroDimensional

/-- Problem 9.2, rational half, in the real-subspace presentation. -/
theorem ct3_rational_real_subspace : CT3 (Set.range ((↑) : ℚ → ℝ)) := by
  let _ := zeroDimensional_real_subspace (show Dense (Set.range ((↑) : ℚ → ℝ))ᶜ from dense_irrational)
  exact ct3_of_secondCountable_zeroDimensional

/-- Problem 9.2, rational half, for the native rational type with its usual topology. -/
theorem ct3_rat : CT3 ℚ := by
  let _ := zeroDimensional_real_subspace
    (show Dense (Set.range ((↑) : ℚ → ℝ))ᶜ from dense_irrational)
  let e := Rat.isEmbedding_coe_real.toHomeomorph
  have : ZeroDimensionalSpace ℚ := by
    rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · exact fun _ h => IsClopen.isOpen h
    · intro x U hx hU
      obtain ⟨V, hV, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen
        (e.isOpenMap U hU) (mem_image_of_mem e hx)
      refine ⟨e ⁻¹' V, hV.preimage e.continuous, hxV, ?_⟩
      intro y hy
      obtain ⟨z, hz, hzy⟩ := hVU hy
      exact e.injective hzy ▸ hz
  exact ct3_of_secondCountable_zeroDimensional

/-- Problem 9.2, irrational half. -/
theorem ct3_irrational : CT3 {x : ℝ | Irrational x} := by
  let _ := zeroDimensional_real_subspace (show Dense {x : ℝ | Irrational x}ᶜ from by
    rw [show {x : ℝ | Irrational x} = (Set.range ((↑) : ℚ → ℝ))ᶜ from rfl, compl_compl]
    exact Rat.denseRange_cast (𝕜 := ℝ))
  exact ct3_of_secondCountable_zeroDimensional

#print axioms ct3_of_secondCountable_zeroDimensional
#print axioms ct3_real_subspace_of_empty_interior
#print axioms ct3_rational_real_subspace
#print axioms ct3_rat
#print axioms ct3_irrational

end ContinuousSeparation.ZeroDimensional
