import ModFiniteClassSemantics

namespace Banerjee
open Equiv Function Set Classical Cardinal Venkataramani
open scoped Cardinal Pointwise
universe u
variable {α : Type u}

/-- Extensional quotient classes really form a partial order under the
relation described in the original paper. -/
theorem actualLe_refl {A : Set (Set α)} (hA : A∈ActualModFin α) : ActualLe A A := by
  obtain ⟨a,rfl⟩ := hA
  exact (actualLe_of_classSet _ _).mpr le_rfl

theorem actualLe_trans {A B C : Set (Set α)} (hAB : ActualLe A B) (hBC : ActualLe B C) : ActualLe A C := by
  obtain ⟨a,b,rfl,rfl,hab⟩ := hAB
  obtain ⟨b',c,hb',rfl,hbc⟩ := hBC
  have h := classSet_injective hb'
  subst b'
  exact (actualLe_of_classSet _ _).mpr (hab.trans hbc)

theorem actualLe_antisymm {A B : Set (Set α)} (hAB : ActualLe A B) (hBA : ActualLe B A) : A=B := by
  obtain ⟨a,b,rfl,rfl,hab⟩ := hAB
  exact congrArg classSet (hab.antisymm ((actualLe_of_classSet _ _).mp hBA))

/-- Globally invariant actual graph of the partial order, on the
extensional class sets. -/
def ActualOrderGraph (α : Type u) : Set (Set (Set α) × Set (Set α)) := {p | ActualLe p.1 p.2}

theorem actualOrderGraph_support (g : Perm α) : g • ActualOrderGraph α=ActualOrderGraph α := by
  have hf (p : Set (Set α) × Set (Set α)) (h : p∈ActualOrderGraph α) (g : Perm α) : g•p∈ActualOrderGraph α := by
    obtain ⟨a,b,ha,hb,hab⟩ := h
    exact (actualLe_image g ⟨a,ha⟩ ⟨b,hb⟩).mpr ⟨a,b,ha,hb,hab⟩
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩; exact hf q hq g
  · intro hp; exact Set.mem_smul_set.mpr ⟨g⁻¹•p,hf p hp g⁻¹,smul_inv_smul g p⟩

theorem actualOrderGraph_members {p : Set (Set α) × Set (Set α)} (h : p∈ActualOrderGraph α) :
    ActualFinSymmetric (α:=α) p := by
  obtain ⟨a,b,ha,hb,_⟩ := h
  have h1 := (finite_symm_iff_actual _).mpr (classSet_symm a)
  have h2 := (finite_symm_iff_actual _).mpr (classSet_symm b)
  rw [ha] at h1; rw [hb] at h2
  exact (finite_symm_iff_actual _).mp (h1.pair h2)

/-- The literal two-colouring graph on genuine unordered two-element
subsets of extensional quotient classes; Boolean colour is a pure label. -/
def ActualTwoColorGraph (α : Type u) : Set (Set (Set (Set α)) × Bool) :=
  {p | ∃ A∈ActualModFin α, ∃ B∈ActualModFin α,
      A≠B ∧ p.1={A,B} ∧ p.2=actualColor p.1}

theorem actualTwoColorGraph_support (g : Perm α) :
    (fun p : Set (Set (Set α)) × Bool => (g•p.1,p.2)) '' ActualTwoColorGraph α = ActualTwoColorGraph α := by
  have hforward (p : Set (Set (Set α)) × Bool) (hp : p∈ActualTwoColorGraph α) (g : Perm α) :
      (g•p.1,p.2)∈ActualTwoColorGraph α := by
    obtain ⟨A,hA,B,hB,hab,hp,hc⟩ := hp
    have hA' := Set.smul_mem_smul_set (a:=g) hA
    have hB' := Set.smul_mem_smul_set (a:=g) hB
    rw [actualModFin_invariant] at hA' hB'
    refine ⟨g•A,hA',g•B,hB',fun h => hab (smul_left_cancel g h),?_,?_⟩
    · rw [hp,Set.smul_set_insert,Set.smul_set_singleton]
    · have hsub : p.1⊆ActualModFin α := by rw [hp]; intro x hx; simp only [mem_insert_iff,mem_singleton_iff] at hx; exact hx.elim (fun h => h.symm ▸ hA) (fun h => h.symm ▸ hB)
      exact hc.trans (actualColor_invariant g p.1 hsub).symm
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩; exact hforward q hq g
  · intro hp
    exact ⟨(g⁻¹•p.1,p.2),hforward p hp g⁻¹,Prod.ext (smul_inv_smul g p.1) rfl⟩

/-- Source's two-element sets of classes have a finite partition support;
all pairs in the two-colouring graph consequently have hereditary
symmetric constituents when interpreted in the original model. -/
theorem actualTwoColorGraph_members {p : Set (Set (Set α)) × Bool} (h : p∈ActualTwoColorGraph α) :
    ActualFinSymmetric (α:=α) p.1 := by
  obtain ⟨A,⟨q,rfl⟩,B,⟨r,rfl⟩,_,hp,_⟩ := h
  rw [hp]
  obtain ⟨P,hP⟩ := (finite_symm_iff_actual _).mpr (classSet_symm q)
  obtain ⟨Q,hQ⟩ := (finite_symm_iff_actual _).mpr (classSet_symm r)
  apply (finite_symm_iff_actual _).mp
  refine ⟨P.common Q,?_⟩
  intro g hg
  rw [Set.smul_set_insert,Set.smul_set_singleton,hP g (P.common_left Q hg),hQ g (P.common_right Q hg)]

end Banerjee
