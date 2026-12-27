import Mathlib.ModelTheory.ElementaryMaps

/-! The high-coordinate comparison is first-order. This module uses the
membership-language formulas for the tail domain and equality of function
values as parameters: it does not require elementary preservation of a
new primitive predicate. -/
namespace KYTailTransfer

open FirstOrder
open scoped FirstOrder

variable {L : Language} {α M N : Type*}
variable [L.Structure M] [L.Structure N]

def bindTail (domain equalValues : L.Formula (α ⊕ Unit)) : L.Formula α :=
  ((Language.BoundedFormula.relabel
    (Sum.elim Sum.inl (fun _ => Sum.inr (0 : Fin 1))) (domain.imp equalValues))).all

theorem realize_bindTail (domain equalValues : L.Formula (α ⊕ Unit)) (v : α → M) :
    (bindTail domain equalValues).Realize v ↔
      ∀ x : M, domain.Realize (Sum.elim v (fun _ => x)) →
        equalValues.Realize (Sum.elim v (fun _ => x)) := by
  change Language.BoundedFormula.Realize (bindTail domain equalValues) v default ↔ _
  rw [bindTail, Language.BoundedFormula.realize_all]
  apply forall_congr'
  intro x
  rw [Language.BoundedFormula.realize_relabel]
  have he : Sum.elim v (Fin.snoc (default : Fin 0 → M) x ∘ Fin.castAdd 0) ∘
      Sum.elim Sum.inl (fun _ : Unit => Sum.inr (0 : Fin 1)) =
      Sum.elim v (fun _ : Unit => x) := by
    funext a
    cases a with
    | inl a => rfl
    | inr b =>
        let d : Fin 0 → M := default
        change @Fin.snoc 0 (fun _ => M) d x 0 = x
        exact @Fin.snoc_last 0 (fun _ => M) x d
  rw [he]
  let z : Fin 0 → M := Fin.snoc (default : Fin 0 → M) x ∘ Fin.natAdd 1
  change Language.BoundedFormula.Realize (domain.imp equalValues) (Sum.elim v (fun _ => x)) z ↔ _
  rw [show z = default by exact Subsingleton.elim _ _]
  exact Language.Formula.realize_imp

/-- Tail agreement transfers by elementarity of one formula in the original
language. No pointwise surjectivity or covering of the new tail is used. -/
theorem elementary_tail_transfer (e : M ↪ₑ[L] N)
    (domain equalValues : L.Formula (α ⊕ Unit)) (v : α → M)
    (old : ∀ x : M, domain.Realize (Sum.elim v (fun _ => x)) →
      equalValues.Realize (Sum.elim v (fun _ => x))) :
    ∀ y : N, domain.Realize (Sum.elim (e ∘ v) (fun _ => y)) →
      equalValues.Realize (Sum.elim (e ∘ v) (fun _ => y)) := by
  exact (realize_bindTail domain equalValues (e ∘ v)).1
    ((e.map_formula (bindTail domain equalValues) v).2
      ((realize_bindTail domain equalValues v).2 old))

#print axioms elementary_tail_transfer

end KYTailTransfer
