import KatetovDoubleFilterCorrespondence
import Mathlib.Order.Filter.CardinalInter

/-! Bardyla--Šupina--Zdomskyy, *Open filters and measurable cardinals*,
published Problem 4.19 (preprint Problem 4.18).

The result is an implication from a measurable cardinal, not an
unconditional ZFC existence theorem nor a formal proof of Con(ZFC). -/
namespace AscendingOpenFilters
open Set Filter Cardinal
open scoped Cardinal
universe u

/-- WithTop ℕ is exactly the usual ascending order ω+1. The filters are
proper, genuinely open-based and free in the source's sense; the
ambient topology is genuinely Hausdorff and infinite. -/
def AscendingOmegaPlusOne : Prop :=
  ∃ (X : Type u) (τ : TopologicalSpace X), @T2Space X τ ∧ Infinite X ∧
    Nonempty (WithTop ℕ ≃o @FreeOpenPoset X τ)

theorem problem419_countableComplete {α : Type u} [Infinite α] (U : Ultrafilter α)
    [CountableInterFilter (U : Filter α)]
    (hfree : ∀ a : α, ({a}:Set α)ᶜ∈U) :
    AscendingOmegaPlusOne.{u} := by
  let _ : T2Space (TreeSpace U) := TreeSpace.hausdorff U hfree
  let r := TreeSpace.root U
  let X := Doubled r
  have hInf : Infinite X := Infinite.of_injective
    (fun a : α => Doubled.second r (TreeSpace.child U r a))
    (fun a b hab => TreeSpace.child_injective U r ((Doubled.second_inj r).mp hab))
  have hbase : Doubled.ClopenRootBase r := by
    intro W hW hr
    exact ⟨TreeSpace.rootSubtree U W,TreeSpace.rootSubtree_open U hW,
      TreeSpace.rootSubtree_compl_open U W,TreeSpace.rootSubtree_root U hr,
      TreeSpace.rootSubtree_subset U W⟩
  refine ⟨X,inferInstance,inferInstance,hInf,?_⟩
  exact ⟨(TreeSpace.intervalIso U).trans (Doubled.realizeIso r hbase)⟩

/-- A measurable cardinal in the standard sense: the uncountable carrier
has a nonprincipal ultrafilter closed under intersections indexed by
fewer than its cardinality. The completeness is the native Mathlib
CardinalInterFilter, not a new axiom. -/
theorem problem419 {α : Type u} (U : Ultrafilter α)
    (hk : ℵ₀ < #α) [CardinalInterFilter (U : Filter α) (#α)]
    (hfree : ∀ a : α, ({a}:Set α)ᶜ∈U) :
    AscendingOmegaPlusOne.{u} := by
  let _ : Infinite α := Cardinal.aleph0_le_mk_iff.mp hk.le
  let _ : CountableInterFilter (U : Filter α) :=
    CardinalInterFilter.toCountableInterFilter _ hk
  exact problem419_countableComplete U hfree

#print axioms problem419_countableComplete
#print axioms problem419
end AscendingOpenFilters
