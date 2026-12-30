import IncreasingUltrafilterRectangles
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Clopen

/-! The genuine one-point ultrafilter spaces and their finite topological
products. -/
namespace FiniteOpenFilterLattices
open Set Filter Cardinal
open scoped Topology Cardinal
universe u

def Point {α : Type u} (_U : Ultrafilter α) := Option α

namespace Point
variable {α : Type u} (U : Ultrafilter α)

def root : Point U := none
def isolated (a : α) : Point U := some a

theorem isolated_ne_root (a : α) : isolated U a≠root U := by
  simp [isolated,root,Point]
theorem isolated_injective : Function.Injective (isolated U) := by
  intro a b h
  simpa [isolated,Point] using h

theorem casesPoint {P : Point U → Prop} (hr : P (root U)) (hi : ∀ a, P (isolated U a)) :
    ∀ x,P x := by
  rintro (_|a)
  · exact hr
  · exact hi a

def neigh (A : Set α) : Set (Point U) := {x | match x with
  | none => True
  | some a => a∈A}

@[simp] theorem root_mem_neigh (A : Set α) : root U∈neigh U A := trivial
@[simp] theorem isolated_mem_neigh (a : α) (A : Set α) :
    isolated U a∈neigh U A ↔ a∈A := Iff.rfl

instance : TopologicalSpace (Point U) where
  IsOpen O := root U∈O → {a | isolated U a∈O}∈U
  isOpen_univ := by intro _; exact univ_mem
  isOpen_inter := by
    intro O P hO hP hr
    exact inter_mem (hO hr.1) (hP hr.2)
  isOpen_sUnion := by
    intro S hS hr
    obtain ⟨O,hO,hrO⟩ := Set.mem_sUnion.mp hr
    exact mem_of_superset (hS O hO hrO) (fun a ha => Set.mem_sUnion.mpr ⟨O,hO,ha⟩)

theorem isOpen_iff (O : Set (Point U)) :
    IsOpen O ↔ (root U∈O → {a | isolated U a∈O}∈U) := Iff.rfl

theorem neigh_open {A : Set α} (hA : A∈U) : IsOpen (neigh U A) := fun _ => hA
theorem neigh_compl_open (A : Set α) : IsOpen (neigh U A)ᶜ :=
  fun h => False.elim (h (root_mem_neigh U A))

theorem root_nbhd_subset {O : Set (Point U)} (hO : IsOpen O) (hr : root U∈O) :
    ∃ A : Set α, A∈U ∧ neigh U A⊆O := by
  refine ⟨{a | isolated U a∈O},hO hr,?_⟩
  intro x
  exact casesPoint U (P:=fun x=>x∈neigh U {a | isolated U a∈O} → x∈O)
    (fun _ => hr) (fun a ha => ha) x

theorem isolated_singleton_open (a : α) : IsOpen ({isolated U a}:Set (Point U)) :=
  fun h => False.elim (isolated_ne_root U a (mem_singleton_iff.mp h).symm)

theorem isolated_singleton_compl_open (hfree : ∀ a : α, ({a}:Set α)ᶜ∈U)
    (a : α) : IsOpen ({isolated U a}:Set (Point U))ᶜ := by
  intro _
  apply mem_of_superset (hfree a)
  intro b hb
  exact fun he => hb (isolated_injective U (mem_singleton_iff.mp he))

theorem all_isolated_open : IsOpen ({root U}:Set (Point U))ᶜ :=
  fun h => False.elim (h (mem_singleton _))

theorem hausdorff (hfree : ∀ a : α, ({a}:Set α)ᶜ∈U) : T2Space (Point U) := by
  constructor
  rintro (_|a) (_|b) h
  · exact False.elim (h rfl)
  · exact ⟨({isolated U b}:Set (Point U))ᶜ,{isolated U b},
      isolated_singleton_compl_open U hfree b,isolated_singleton_open U b,
      fun he => h (mem_singleton_iff.mp he),mem_singleton _,disjoint_compl_left⟩
  · exact ⟨{isolated U a},({isolated U a}:Set (Point U))ᶜ,
      isolated_singleton_open U a,isolated_singleton_compl_open U hfree a,
      mem_singleton _,fun he => h (mem_singleton_iff.mp he).symm,disjoint_compl_right⟩
  · exact ⟨{isolated U a},{isolated U b},isolated_singleton_open U a,isolated_singleton_open U b,
      mem_singleton _,mem_singleton _,Set.disjoint_singleton.mpr h⟩

theorem cardinal_eq (hα : ℵ₀≤#α) : #(Point U)=#α := by
  change #(Option α)=#α
  rw [Cardinal.mk_option,Cardinal.add_one_eq hα]

noncomputable def layerUltra (b : Prop) [Decidable b] : Ultrafilter (Point U) :=
  if b then U.map (isolated U) else pure (root U)

theorem layerUltra_complete (b : Prop) [Decidable b] (κ : Cardinal.{u})
    (h : CardinalInterFilter (U : Filter α) κ) :
    CardinalInterFilter (layerUltra U b : Filter (Point U)) κ := by
  let _ := h
  by_cases hb : b
  · rw [layerUltra,ite_eq_left hb,Ultrafilter.coe_map]
    infer_instance
  · rw [layerUltra,ite_eq_right hb,Ultrafilter.coe_pure,←principal_singleton]
    infer_instance

theorem layerUltra_true {b : Prop} [Decidable b] (hb : b) {C : Set (Point U)}
    (hC : C∈layerUltra U b) : {a | isolated U a∈C}∈U := by
  rw [layerUltra,ite_eq_left hb,Ultrafilter.mem_map] at hC
  exact hC

theorem layerUltra_false {b : Prop} [Decidable b] (hb : ¬b) {C : Set (Point U)}
    (hC : C∈layerUltra U b) : root U∈C := by
  simpa only [layerUltra,ite_eq_right hb,Ultrafilter.mem_pure] using hC

end Point

section Product
variable {n : ℕ} {A : Fin n → Type u} (U : ∀ i, Ultrafilter (A i))

abbrev ProductSpace := ∀ i, Point (U i)

def productRoot : ProductSpace U := fun i => Point.root (U i)

def box (C : ∀ i, Set (Point (U i))) : Set (ProductSpace U) := rectangle C

theorem box_eq_pi (C : ∀ i, Set (Point (U i))) : box U C=Set.pi univ C := by
  ext x; simp [box,rectangle,Set.mem_pi]

theorem box_open (C : ∀ i, Set (Point (U i))) (hC : ∀ i, IsOpen (C i)) : IsOpen (box U C) := by
  rw [box_eq_pi]
  exact isOpen_set_pi Set.finite_univ (fun i _ => hC i)

def rootBox (C : ∀ i, Set (A i)) : Set (ProductSpace U) :=
  box U (fun i => Point.neigh (U i) (C i))

theorem rootBox_open (C : ∀ i, Set (A i)) (hC : ∀ i,C i∈U i) : IsOpen (rootBox U C) :=
  box_open U _ (fun i => Point.neigh_open (U i) (hC i))

theorem rootBox_contains (C : ∀ i, Set (A i)) : productRoot U∈rootBox U C :=
  fun i => Point.root_mem_neigh (U i) (C i)

theorem rootBox_clopen_compl (C : ∀ i, Set (A i)) : IsOpen (rootBox U C)ᶜ := by
  classical
  have he : (rootBox U C)ᶜ = ⋃ i, (fun x : ProductSpace U => x i) ⁻¹' (Point.neigh (U i) (C i))ᶜ := by
    ext x
    simp [rootBox,box,rectangle,not_forall]
  rw [he]
  exact isOpen_iUnion fun i => (Point.neigh_compl_open (U i) (C i)).preimage (continuous_apply i)

theorem rootBox_basis {O : Set (ProductSpace U)} (hO : IsOpen O)
    (hr : productRoot U∈O) :
    ∃ C : ∀ i, Set (A i), (∀ i,C i∈U i) ∧ rootBox U C⊆O := by
  have hmem := hO.mem_nhds hr
  rw [nhds_pi] at hmem
  obtain ⟨I,hI,R,hR,hRO⟩ := Filter.mem_pi.mp hmem
  choose S hSR hSopen hSroot using fun i => mem_nhds_iff.mp (hR i)
  choose C hC hCS using fun i => Point.root_nbhd_subset (U i) (hSopen i) (hSroot i)
  exact ⟨C,hC,fun x hx => hRO (fun i hi => hSR i (hCS i (hx i)))⟩

theorem product_hausdorff (hfree : ∀ i a, ({a}:Set (A i))ᶜ∈U i) :
    T2Space (ProductSpace U) := by
  let _ : ∀ i, T2Space (Point (U i)) := fun i => Point.hausdorff (U i) (hfree i)
  infer_instance

end Product
end FiniteOpenFilterLattices
