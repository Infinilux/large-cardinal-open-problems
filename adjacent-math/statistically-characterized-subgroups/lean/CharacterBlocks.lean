import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Discrete

open scoped BigOperators Classical
open Set
namespace CompactIdealCounterexample
noncomputable section

abbrev V (k : ℕ) := Fin (k+1) → ZMod 2
abbrev B (k : ℕ) := {v : V k // v ≠ 0}
abbrev Index := Σ k, B k
abbrev G := ∀ k : ℕ, V k

-- Equip the finite field with its discrete topology and the group with
-- the product topology (not the discrete topology on the infinite product).
instance : TopologicalSpace (ZMod 2) := ⊥
instance : DiscreteTopology (ZMod 2) := ⟨rfl⟩
instance : CompactSpace (ZMod 2) := Finite.compactSpace
instance : IsTopologicalAddGroup (ZMod 2) :=
  { continuous_add := continuous_of_discreteTopology, continuous_neg := continuous_of_discreteTopology }

def dot {k : ℕ} (f v : V k) : ZMod 2 := ∑ i, f i * v i

def basis (k : ℕ) (i : Fin (k+1)) : V k := fun j => if j=i then 1 else 0

theorem basis_nonzero (k : ℕ) (i : Fin (k+1)) : basis k i ≠ 0 := by
  intro h
  have hh := congrFun h i
  simp [basis] at hh

theorem dot_basis {k : ℕ} (f : V k) (i : Fin (k+1)) : dot f (basis k i) = f i := by
  simp [dot,basis,mul_ite]

theorem dot_sub_left {k : ℕ} (f g v : V k) : dot (f-g) v = dot f v - dot g v := by
  simp only [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem dot_add_right {k : ℕ} (f v w : V k) : dot f (v+w) = dot f v + dot f w := by
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

instance : Countable Index := inferInstance
instance : Infinite Index := Infinite.of_injective
  (fun k => (⟨k,⟨basis k 0,basis_nonzero k 0⟩⟩ : Index)) (fun _ _ h => congrArg Sigma.fst h)

def enumerate : ℕ ≃ Index := nonempty_equiv_of_countable.some

/-- Cover each selected character in a block by a test vector on which
its finite-field value is nonzero. -/
def Covers (S : Set Index) (k : ℕ) (w : Finset (V k)) : Prop :=
  ∀ f : B k, (⟨k,f⟩ : Index) ∈ S → ∃ v ∈ w, dot f.val v ≠ 0

theorem covers_mono {S T : Set Index} (h : S ⊆ T) {k : ℕ} {w : Finset (V k)} :
    Covers T k w → Covers S k w := fun hc f hf => hc f (h hf)

theorem covers_union {S T : Set Index} {k : ℕ} {w z : Finset (V k)}
    (h : Covers S k w) (g : Covers T k z) : Covers (S ∪ T) k (w ∪ z) := by
  intro f hf
  rcases hf with hf | hf
  · obtain ⟨v,hv,hn⟩ := h f hf
    exact ⟨v,Finset.mem_union_left _ hv,hn⟩
  · obtain ⟨v,hv,hn⟩ := g f hf
    exact ⟨v,Finset.mem_union_right _ hv,hn⟩

theorem covers_iUnion_finset {α : Type} (s : Finset α) (S : α → Set Index) {k : ℕ}
    (w : α → Finset (V k)) (h : ∀ i ∈ s, Covers (S i) k (w i)) :
    Covers (⋃ i ∈ s, S i) k (s.biUnion w) := by
  intro f hf
  simp only [Set.mem_iUnion] at hf
  obtain ⟨i,hi,hf⟩ := hf
  obtain ⟨v,hv,hn⟩ := h i hi f hf
  exact ⟨v,Finset.mem_biUnion.mpr ⟨i,hi,hv⟩,hn⟩

theorem covers_all_lower {k : ℕ} {w : Finset (V k)} (h : Covers Set.univ k w) : k+1 ≤ w.card := by
  let E : V k → (↥w → ZMod 2) := fun f v => dot f v.val
  have hE : Function.Injective E := by
    intro f g he
    by_contra hn
    let a : B k := ⟨f-g,sub_ne_zero.mpr hn⟩
    obtain ⟨v,hv,hval⟩ := h a (Set.mem_univ _)
    have hh : dot f v = dot g v := congrFun he ⟨v,hv⟩
    exact hval (by change dot (f-g) v = 0; rw [dot_sub_left,hh,sub_self])
  have hc := Fintype.card_le_of_injective E hE
  have hcardV : Fintype.card (V k) = 2^(k+1) := by simp [V,Fintype.card_pi,ZMod.card]
  have hcardW : Fintype.card (↥w → ZMod 2) = 2^w.card := by simp [Fintype.card_pi,ZMod.card]
  rw [hcardV,hcardW] at hc
  exact le_of_not_gt (fun hn => (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) hn)) hc)

/-- Actual circle-valued continuous additive characters of the compact
abelian product. -/
def character (j : Index) : G →+ UnitAddCircle where
  toFun x := ZMod.toAddCircle (dot j.2.val (x j.1))
  map_zero' := by simp [dot]
  map_add' x y := by simp only [Pi.add_apply,dot_add_right,map_add]

theorem character_continuous (j : Index) : Continuous (character j : G → UnitAddCircle) := by
  exact (continuous_of_discreteTopology (f := fun v : V j.1 => ZMod.toAddCircle (dot j.2.val v))).comp
    (continuous_apply j.1)

theorem character_nontrivial (j : Index) : ∃ x : G, character j x ≠ 0 := by
  obtain ⟨k,f⟩ := j
  have h : ∃ i, f.val i ≠ 0 := by
    by_contra! hn
    exact f.property (funext hn)
  obtain ⟨i,hi⟩ := h
  refine ⟨fun l => if h : l=k then h.symm ▸ basis k i else 0,?_⟩
  change ZMod.toAddCircle (dot f.val (if h : k=k then h.symm ▸ basis k i else 0)) ≠ 0
  simp [dot_basis,hi]

theorem bad_at_point_covered (x : G) (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    Covers {j | ε ≤ ‖character j x‖} k {x k} := by
  intro f hf
  refine ⟨x k,Finset.mem_singleton_self _,?_⟩
  intro h
  change ε ≤ ‖ZMod.toAddCircle (dot f.val (x k))‖ at hf
  simp [h] at hf
  exact (not_le_of_gt hε) hf

#print axioms covers_all_lower
#print axioms character_continuous
#print axioms character_nontrivial
#print axioms bad_at_point_covered
end
end CompactIdealCounterexample
