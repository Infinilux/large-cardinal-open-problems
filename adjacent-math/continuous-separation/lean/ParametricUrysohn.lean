import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.UrysohnsLemma

open Set Filter Topology
open scoped Classical

namespace ContinuousSeparation.ParametricUrysohn

attribute [local instance] TopologicalSpace.vietoris

variable {X : Type*} [TopologicalSpace X]

/-- The space of nonempty closed subsets with the restricted, full Vietoris topology. -/
def ClosedStar (X : Type*) [TopologicalSpace X] :=
  {F : Set X // IsClosed F ∧ F.Nonempty}

instance : TopologicalSpace (ClosedStar X) :=
  inferInstanceAs (TopologicalSpace {F : Set X // IsClosed F ∧ F.Nonempty})

/-- Disjoint ordered pairs of nonempty closed sets, with the subspace topology. -/
def ClosedPair (X : Type*) [TopologicalSpace X] :=
  {p : ClosedStar X × ClosedStar X // Disjoint p.1.1 p.2.1}

instance : TopologicalSpace (ClosedPair X) :=
  inferInstanceAs (TopologicalSpace {p : ClosedStar X × ClosedStar X // Disjoint p.1.1 p.2.1})

/-- Continuous closed-cover separation of disjoint closed pairs, the CT₄ axiom. -/
def CT4 (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : ClosedPair X → ClosedStar X × ClosedStar X,
    Continuous f ∧ ∀ p, Disjoint p.1.1.1 (f p).1.1 ∧
      Disjoint p.1.2.1 (f p).2.1 ∧ (f p).1.1 ∪ (f p).2.1 = univ

/-- CT₄ implies ordinary normality, with empty sets treated separately. -/
theorem normalSpace_of_ct4 (h : CT4 X) : NormalSpace X := by
  obtain ⟨f, _, hc⟩ := h
  refine ⟨fun A B hA hB hAB => ?_⟩
  rcases eq_empty_or_nonempty A with rfl | hA'
  · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, empty_disjoint _⟩
  rcases eq_empty_or_nonempty B with rfl | hB'
  · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, disjoint_empty _⟩
  let p : ClosedPair X := ⟨(⟨A, hA, hA'⟩, ⟨B, hB, hB'⟩), hAB⟩
  obtain ⟨hAR, hBL, hcover⟩ := hc p
  refine ⟨(f p).1.1ᶜ, (f p).2.1ᶜ, (f p).1.2.1.isOpen_compl,
    (f p).2.2.1.isOpen_compl, fun _ ha hb => Set.disjoint_left.mp hAR ha hb,
    fun _ ha hb => Set.disjoint_left.mp hBL ha hb, Set.disjoint_left.mpr fun x hx hy => ?_⟩
  have hu : x ∈ (f p).1.1 ∪ (f p).2.1 := hcover.symm ▸ mem_univ x
  exact hu.elim hx hy

section

variable {H : Type*} [TopologicalSpace H]

/-- The incidence set of a closed-set family, in the product with the base space. -/
def incidence (A : H → ClosedStar X) : Set (H × X) := {p | p.2 ∈ (A p.1).1}

/-- A point avoiding a closed-set value continues to avoid neighboring values and nearby points.
The only hyperspace condition used is a Vietoris upper-open neighborhood. -/
theorem isClosed_incidence [T1Space X] [NormalSpace X] {A : H → ClosedStar X}
    (hA : Continuous A) : IsClosed (incidence A) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have hd : Disjoint ({p.2} : Set X) (A p.1).1 :=
    Set.disjoint_left.mpr (fun _ hq hx => by
      apply hp
      change p.2 ∈ (A p.1).1
      exact (mem_singleton_iff.mp hq) ▸ hx)
  obtain ⟨u, v, hu, hv, hxu, hAv, huv⟩ :=
    normal_separation isClosed_singleton (A p.1).2.1 hd
  let V : Set H := (fun j => (A j).1) ⁻¹' v.powerset
  have hV : IsOpen V := hv.powerset_vietoris.preimage (continuous_subtype_val.comp hA)
  have hpVu : p ∈ V ×ˢ u := ⟨hAv, hxu rfl⟩
  refine mem_of_superset ((hV.prod hu).mem_nhds hpVu) (fun q hq hq' => ?_)
  exact Set.disjoint_left.mp huv hq.2 (hq.1 hq')

/-- The Urysohn construction invariant: sandwich the proposed closed/open sets between
incidence conditions of an actual continuously varying disjoint closed pair. -/
private def Sandwiched (C U : Set (H × X)) : Prop :=
  ∃ A B : H → ClosedStar X, Continuous A ∧ Continuous B ∧
    (∀ j, Disjoint (A j).1 (B j).1) ∧ C ⊆ incidence A ∧ (incidence B)ᶜ ⊆ U

private theorem interpolate [T1Space X] [NormalSpace X] (h : CT4 X) {C U : Set (H × X)}
    (hP : Sandwiched C U) : ∃ V : Set (H × X), IsOpen V ∧ C ⊆ V ∧ closure V ⊆ U ∧
      Sandwiched C V ∧ Sandwiched (closure V) U := by
  obtain ⟨f, hf, hsep⟩ := h
  obtain ⟨A, B, hA, hB, hAB, hCA, hBU⟩ := hP
  let p (j : H) : ClosedPair X := ⟨(A j, B j), hAB j⟩
  have hp : Continuous p := (hA.prodMk hB).subtype_mk _
  let R (j : H) := (f (p j)).1
  let L (j : H) := (f (p j)).2
  have hR : Continuous R := continuous_fst.comp (hf.comp hp)
  have hL : Continuous L := continuous_snd.comp (hf.comp hp)
  have hAR (j : H) : Disjoint (A j).1 (R j).1 := (hsep (p j)).1
  have hLB (j : H) : Disjoint (L j).1 (B j).1 := (hsep (p j)).2.1.symm
  have hAL : incidence A ⊆ (incidence R)ᶜ :=
    fun q hq hr => Set.disjoint_left.mp (hAR q.1) hq hr
  have hRL : (incidence R)ᶜ ⊆ incidence L := by
    intro q hq
    have hv : q.2 ∈ (R q.1).1 ∪ (L q.1).1 := (hsep (p q.1)).2.2.symm ▸ mem_univ q.2
    exact hv.resolve_left hq
  have hLU : incidence L ⊆ U :=
    (show incidence L ⊆ (incidence B)ᶜ from
      fun q hq hb => Set.disjoint_left.mp (hLB q.1) hq hb).trans hBU
  let V := (incidence R)ᶜ
  have hclose : closure V ⊆ incidence L := closure_minimal hRL (isClosed_incidence hL)
  exact ⟨V, (isClosed_incidence hR).isOpen_compl, hCA.trans hAL, hclose.trans hLU,
    ⟨A, R, hA, hR, hAR, hCA, Subset.rfl⟩, ⟨L, B, hL, hB, hLB, hclose, hBU⟩⟩

private theorem parametric_of_families [T1Space X] (h : CT4 X)
    {A B : H → ClosedStar X} (hA : Continuous A) (hB : Continuous B)
    (hAB : ∀ j, Disjoint (A j).1 (B j).1) :
    ∃ u : H × X → Set.Icc (0 : ℝ) 1, Continuous u ∧
      (∀ j x, x ∈ (A j).1 → (u (j, x)).1 = 0) ∧
      ∀ j x, x ∈ (B j).1 → (u (j, x)).1 = 1 := by
  have : NormalSpace X := normalSpace_of_ct4 h
  let c : Urysohns.CU (Sandwiched (H := H) (X := X)) :=
    { C := incidence A
      U := (incidence B)ᶜ
      P_C_U := ⟨A, B, hA, hB, hAB, Subset.rfl, Subset.rfl⟩
      closed_C := isClosed_incidence hA
      open_U := (isClosed_incidence hB).isOpen_compl
      subset := fun q hq hb => Set.disjoint_left.mp (hAB q.1) hq hb
      hP := fun _ hp _ _ => interpolate h hp }
  exact ⟨fun p => ⟨c.lim p, c.lim_mem_Icc p⟩, c.continuous_lim.subtype_mk _,
    fun j x hx => c.lim_of_mem_C (j, x) hx,
    fun j x hx => c.lim_of_notMem_U (j, x) (fun hp => hp hx)⟩

end

/-- Parametric Urysohn separation. Both arbitrary nonempty closed sets and the evaluation
point vary jointly continuously, with the input hyperspace carrying the full Vietoris topology. -/
theorem parametric_urysohn [T1Space X] (h : CT4 X) :
    ∃ u : ClosedPair X × X → Set.Icc (0 : ℝ) 1, Continuous u ∧
      (∀ p x, x ∈ p.1.1.1 → (u (p, x)).1 = 0) ∧
      ∀ p x, x ∈ p.1.2.1 → (u (p, x)).1 = 1 :=
  parametric_of_families h (continuous_fst.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val) (fun p => p.2)

#print axioms normalSpace_of_ct4
#print axioms isClosed_incidence
#print axioms parametric_urysohn

end ContinuousSeparation.ParametricUrysohn
