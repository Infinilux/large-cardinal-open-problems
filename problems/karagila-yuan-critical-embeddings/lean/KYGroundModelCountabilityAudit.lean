import Mathlib.ModelTheory.Satisfiability
import Mathlib.SetTheory.ZFC.Basic

/-! An audit of the countability premise in the head-generic theorem.
First-order satisfiability and countable transitive set models are not conflated. -/

namespace KaragilaYuan.CountabilityAudit

open Cardinal FirstOrder
universe u

/-- What Löwenheim–Skolem supplies in the countable-language case: an externally
countable first-order model. The conclusion says nothing about well-foundedness
or transitivity of its membership interpretation. -/
theorem countable_firstOrder_model {L : Language.{u,u}} {T : L.Theory}
    (hL : L.card ≤ ℵ₀) (h : ∃ M : Language.Theory.ModelType.{u,u,u} T, Infinite M) :
    ∃ N : Language.Theory.ModelType.{u,u,u} T, Countable N := by
  obtain ⟨N, hN⟩ := Language.Theory.exists_model_card_eq h (ℵ₀ : Cardinal.{u}) le_rfl
    (by simpa using hL)
  exact ⟨N, Cardinal.mk_le_aleph0_iff.mp hN.le⟩

/-- A simple witness that external countability and extensionality by themselves do not
suffice for a transitive set representation: the integer strict order is extensional. -/
theorem int_lt_extensional {x y : ℤ} (h : ∀ z : ℤ, z < x ↔ z < y) : x = y := by
  apply le_antisymm
  · by_contra! hlt
    exact (lt_irrefl y) ((h y).mp hlt)
  · by_contra! hlt
    exact (lt_irrefl x) ((h x).mpr hlt)

/-- Indeed, no map from the integer strict order sends every edge to actual ZFSet membership.
This is a counterexample to upgrading countability plus extensionality to transitivity,
not a claim that this small relation models ZFC. -/
theorem no_int_lt_membership_realization :
    ¬ ∃ f : ℤ → ZFSet.{u}, ∀ x y, x < y → f x ∈ f y := by
  rintro ⟨f, hf⟩
  apply (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).false
  refine ⟨fun n : ℕ => f (-(n : ℤ)), fun n => ?_⟩
  apply hf
  omega

theorem countable_extensional_relation_without_set_realization :
    Countable ℤ ∧ (∀ x y : ℤ, (∀ z : ℤ, z < x ↔ z < y) → x = y) ∧
      (¬ ∃ f : ℤ → ZFSet.{u}, ∀ x y, x < y → f x ∈ f y) :=
  ⟨inferInstance, fun _ _ => int_lt_extensional, no_int_lt_membership_realization⟩

#print axioms KaragilaYuan.CountabilityAudit.countable_firstOrder_model
#print axioms KaragilaYuan.CountabilityAudit.countable_extensional_relation_without_set_realization

end KaragilaYuan.CountabilityAudit
