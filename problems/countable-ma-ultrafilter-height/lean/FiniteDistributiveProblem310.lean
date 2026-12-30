import ConcreteFiniteLayerSpace
import FreeOpenFilterDistributivity
import LowerSetNonemptyUpsetIso
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.WithTopBot

/-! Bardyla--Šupina--Zdomskyy, *Open filters and measurable cardinals*,
Problem 3.10. The exact relative classification under sufficiently many
measurable cardinals. The stronger order-dimension bound of the companion
paper is not asserted here. -/
namespace FiniteOpenFilterLattices
open Set Filter Cardinal AscendingOpenFilters
open scoped Topology Cardinal
universe u v

/-- Actual entirety of proper free open-based filters of an infinite
Hausdorff space, ordered by inclusion of filter families. -/
def Representable (L : Type v) [LE L] : Prop :=
  ∃ (X : Type u) (τ : TopologicalSpace X), @T2Space X τ ∧ Infinite X ∧
    Nonempty (L ≃o @FreeOpenPoset X τ)

/-- A finite increasing sequence of distinct measurable cardinals: carriers
with strictly increasing uncountable cardinalities and native nonprincipal
carrier-complete ultrafilters. The empty sequence is allowed. -/
def HasMeasurables (k : ℕ) : Prop :=
  ∃ W : Fin k → (Σ α : Type u, Ultrafilter α),
    StrictMono (fun i => #(W i).1) ∧
    (∀ i, ℵ₀ < #(W i).1) ∧
    (∀ i, CardinalInterFilter ((W i).2 : Filter (W i).1) (#(W i).1)) ∧
    (∀ i (a : (W i).1), ({a}:Set (W i).1)ᶜ∈(W i).2)

/-- Prepend a free ultrafilter on a countable carrier. Thus k measurable
cardinals supply the k+1 coordinate system, exactly as in the paper. -/
theorem prepend_measurables (k : ℕ) (hm : HasMeasurables.{u} k) :
    ∃ (A : Fin (k+1) → Type u) (U : ∀ i, Ultrafilter (A i)),
      (∀ i, ℵ₀ ≤ #(A i)) ∧ StrictMono (fun i => #(A i)) ∧
      (∀ i, 0 < i.val → CardinalInterFilter (U i : Filter (A i)) (#(A i))) ∧
      (∀ i (a : A i), ({a}:Set (A i))ᶜ∈U i) := by
  classical
  obtain ⟨W,hmono,hcard,hcomplete,hfree⟩ := hm
  let z : Σ α : Type u, Ultrafilter α := ⟨ULift.{u} ℕ,hyperfilter (ULift.{u} ℕ)⟩
  let V : Fin (k+1) → (Σ α : Type u, Ultrafilter α) := Fin.cons z W
  let A : Fin (k+1) → Type u := fun i => (V i).1
  let U : ∀ i, Ultrafilter (A i) := fun i => (V i).2
  have hA0 : #(A 0)=ℵ₀ := by simp [A,V]
  have hAs : ∀ i : Fin k, #(A i.succ)=#(W i).1 := by
    intro i; simp [A,V]
  refine ⟨A,U,?_,?_,?_,?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => rw [hA0]
    | succ i => exact (hAs i).symm ▸ (hcard i).le
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact False.elim (lt_irrefl _ hij)
      | succ j =>
        change #(A 0)<#(A j.succ)
        rw [hA0,hAs]
        exact hcard j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact False.elim (by change i.val+1 < 0 at hij;omega)
      | succ j =>
        change #(A i.succ)<#(A j.succ)
        rw [hAs,hAs]
        exact hmono (by change i.val < j.val; change i.val+1 < j.val+1 at hij; omega)
  · intro i hi
    induction i using Fin.cases with
    | zero => exact False.elim (by change 0 < 0 at hi;omega)
    | succ i =>
      let CProp (w : Σ α : Type u, Ultrafilter α) : Prop :=
        CardinalInterFilter (w.2 : Filter w.1) (#w.1)
      change CProp (V i.succ)
      exact (congrArg CProp (show V i.succ=W i from Fin.cons_succ _ _ _)).mpr (hcomplete i)
  · intro i
    induction i using Fin.cases with
    | zero =>
      let FProp (w : Σ α : Type u, Ultrafilter α) : Prop :=
        ∀ a : w.1, ({a}:Set w.1)ᶜ∈w.2
      change FProp (V 0)
      exact (congrArg FProp (show V 0=z from Fin.cons_zero _ _)).mpr
        (fun a => Set.Finite.compl_mem_hyperfilter (Set.finite_singleton a))
    | succ i =>
      let FProp (w : Σ α : Type u, Ultrafilter α) : Prop :=
        ∀ a : w.1, ({a}:Set w.1)ᶜ∈w.2
      change FProp (V i.succ)
      exact (congrArg FProp (show V i.succ=W i from Fin.cons_succ _ _ _)).mpr (hfree i)

/-- The topology construction for the lattice of all lower sets of a finite
partial order, using a coordinate for each element and one new top element. -/
theorem realize_lowerSets {P : Type v} [PartialOrder P] [Finite P] {n : ℕ}
    {A : Fin n → Type u} (U : ∀ i, Ultrafilter (A i)) (e : WithTop P ≃ Fin n)
    (hinf : ∀ i, ℵ₀≤#(A i)) (hinc : StrictMono (fun i => #(A i)))
    (hcomp : ∀ i, 0 < i.val → CardinalInterFilter (U i:Filter (A i)) (#(A i)))
    (hfree : ∀ i (a : A i), ({a}:Set (A i))ᶜ∈U i) :
    Representable.{u,v} (LowerSet P) := by
  classical
  let _ : T2Space (LayerSpace U e) := layer_hausdorff U e hfree
  let r := layerRoot U e
  let X := Doubled r
  let i0 : Fin n := e ⊤
  let _ : Infinite (A i0) := Cardinal.aleph0_le_mk_iff.mp (hinf i0)
  choose base hbase using fun i => Filter.nonempty_of_mem (show (univ:Set (A i))∈(U i:Filter (A i)) from univ_mem)
  let f (a : A i0) : LayerSpace U e :=
    ⟨fun i => Point.isolated (U i) (Function.update base i0 a i),Or.inr ⟨⊤,by
      ext i
      simp [support,coordSet,Point.isolated_ne_root]⟩⟩
  have hf : Function.Injective f := by
    intro b c h
    have he := congrArg (fun x : LayerSpace U e => x.val i0) h
    change Point.isolated (U i0) (Function.update base i0 b i0)=
      Point.isolated (U i0) (Function.update base i0 c i0) at he
    exact Point.isolated_injective (U i0) (by simpa only [Function.update_self] using he)
  have hInf : Infinite X :=
    Infinite.of_injective (fun a : A i0 => Doubled.second r (f a))
      (fun b c h => hf ((Doubled.second_inj r).mp h))
  have hD := concrete_layer_axioms U e hinf hinc hcomp
  have hrootbase : Doubled.ClopenRootBase r := layer_clopen_root_base U e
  refine ⟨X,inferInstance,inferInstance,hInf,?_⟩
  exact ⟨(lowerSetIso (P:=P)).trans ((finiteLayerIso r (D U e) hD).trans
    (Doubled.realizeIso r hrootbase))⟩

theorem problem310_sufficient (L : Type v) [DistribLattice L] [Finite L] [Nonempty L]
    (hm : HasMeasurables.{u} (Nat.card {a : L // SupIrred a})) :
    Representable.{u,v} L := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let _ : OrderBot L := Fintype.toOrderBot L
  let P := {a : L // SupIrred a}
  let k := Nat.card P
  let _ : Fintype P := Fintype.ofFinite P
  have hc : Fintype.card (WithTop P)=k+1 := by
    change Fintype.card (Option P)=Nat.card P+1
    rw [Fintype.card_option,Nat.card_eq_fintype_card]
  let e : WithTop P ≃ Fin (k+1) := (Fintype.equivFin _).trans (finCongr hc)
  obtain ⟨A,U,hinf,hinc,hcomp,hfree⟩ := prepend_measurables k hm
  obtain ⟨X,τ,hX,hInf,⟨g⟩⟩ := realize_lowerSets U e hinf hinc hcomp hfree
  exact ⟨X,τ,hX,hInf,⟨(OrderIso.lowerSetSupIrred (α:=L)).trans g⟩⟩

/-- The necessary direction has absolutely no large-cardinal hypothesis. -/
theorem problem310_necessary (L : Type v) [Lattice L] (h : Representable.{u,v} L) :
    ∀ a b c : L, a⊓(b⊔c)=(a⊓b)⊔(a⊓c) := by
  obtain ⟨X,τ,_,_,⟨e⟩⟩ := h
  let _ : TopologicalSpace X := τ
  exact represented_distributive e

/-- The exact finite-lattice classification conditional on the paper's
explicit measurable-cardinal bound. This is not an unconditional ZFC
sufficiency theorem. -/
theorem problem310 (L : Type v) [Lattice L] [Finite L] [Nonempty L]
    (hm : HasMeasurables.{u} (Nat.card {a : L // SupIrred a})) :
    Representable.{u,v} L ↔ ∀ a b c : L, a⊓(b⊔c)=(a⊓b)⊔(a⊓c) := by
  constructor
  · exact problem310_necessary L
  · intro hd
    let _ : DistribLattice L := DistribLattice.ofInfSupLe fun a b c => (hd a b c).le
    exact problem310_sufficient L hm

#print axioms problem310_necessary
#print axioms problem310_sufficient
#print axioms problem310
end FiniteOpenFilterLattices
