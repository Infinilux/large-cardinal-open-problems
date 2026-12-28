import PartitionUniformRefinement
import PartitionChoice

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal Pointwise
universe u v
variable {α : Type u} {X : Type v} [MulAction (Perm α) X]

/-- Below the threshold, all choices can be moved into one common
support before making the ambient selection. No internal choice is used. -/
theorem threshold_choice_positive (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (hα : θ<#α)
    (hsmall : #α<ℵ_ (Order.succ θ).ord) (W : Set (Set X))
    (hW : FMOrdinalWO (α:=α) θ W)
    (hEach : ∀ S∈W, S.Nonempty ∧ ∀x∈S, SymmetricObject (α:=α) θ x) :
    SupportedChoice (α:=α) θ W := by
  obtain ⟨P,hP⟩ := (ordinalWO_iff_pointwise θ W).mp hW
  obtain ⟨R,hRP,hR⟩ := threshold_uniform P hθ hα hsmall
  have hh (S : W) : ∃ y∈S.val, ∀ g : Perm α, Preserves R.lab g → g • y=y := by
    obtain ⟨x,hx⟩ := (hEach S S.property).1
    obtain ⟨Q,hQ⟩ := (hEach S S.property).2 x hx
    obtain ⟨pi,hpi,hfix⟩ := hR Q
    refine ⟨pi • x,?_,?_⟩
    · have h := hP pi hpi S S.property
      rw [← h]
      exact Set.smul_mem_smul_set hx
    · intro g hg
      have h := hQ (pi⁻¹*g*pi) (hfix g hg)
      have he := congrArg (fun z : X => pi•z) h
      simpa [mul_smul] using he
  choose c hc hfc using hh
  refine ⟨c,hc,⟨R,?_⟩⟩
  intro g hg
  apply pointwise_smul_eq
  rintro p ⟨S,rfl⟩
  exact Prod.ext (hP g (hRP g hg) S S.property) (hfc S g hg)

theorem threshold_acwo_positive (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (hα : θ<#α) (hsmall : #α<ℵ_ (Order.succ θ).ord) :
    PartitionACWO α θ := by
  intro X _ W hW hEach
  exact threshold_choice_positive θ hθ hα hsmall W hW hEach

end Venkataramani

#print axioms Venkataramani.threshold_acwo_positive
