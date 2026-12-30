import PartitionChoicePositive
import PartitionChoiceNegative

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal Pointwise
universe u
variable {α : Type u}

/-- Venkataramani, Choice principles in countable partition models,
Question 10.3, first independent question (arXiv:2610.29752v1).

The exact supported-choice threshold holds for every infinite θ<κ,
where κ is the cardinality of the atom set. This is the source's
permutation-model assertion, not a pure-ZF forcing claim. The separate
question about transfinite dependent choice is not asserted. -/
theorem question10_3_first (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (hα : θ<#α) :
    PartitionACWO α θ ↔ #α < ℵ_ (Order.succ θ).ord := by
  constructor
  · intro h
    by_contra! hbig
    exact threshold_acwo_negative θ hθ hbig h
  · exact threshold_acwo_positive θ hθ hα

end Venkataramani

#print axioms Venkataramani.question10_3_first
