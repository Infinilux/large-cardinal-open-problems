import PartitionTwoBalanced
import PartitionFibers

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal
universe u
variable {α β : Type u}

noncomputable def localBalancedPerm (p : α→β) (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (i : β) : Perm (Fiber p i) :=
  if h : θ<#(Fiber p i) then (exists_balanced (hθ.trans h.le)).choose else 1

theorem localBalanced_big (p : α→β) (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (i : β)
    (h : θ<#(Fiber p i)) : Balanced (localBalancedPerm p θ hθ i) := by
  unfold localBalancedPerm
  rw [dite_eq_left h]
  exact (exists_balanced (hθ.trans h.le)).choose_spec

theorem localBalanced_invol (p : α→β) (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (i : β) :
    Involutive (localBalancedPerm p θ hθ i) := by
  by_cases h : θ<#(Fiber p i)
  · exact (localBalanced_big p θ hθ i h).1
  · unfold localBalancedPerm
    rw [dite_eq_right h]
    exact fun _ => rfl

abbrev LargeLabels (p : α→β) (θ : Cardinal.{u}) := {i : β // θ<#(Fiber p i)}

noncomputable def largePartEquiv (p : α→β) (θ : Cardinal.{u}) :
    (Σ i : LargeLabels p θ, Fiber p i.val) ≃ ((SmallPart p θ)ᶜ : Set α) := by
  let f : (Σ i : LargeLabels p θ, Fiber p i.val) → ((SmallPart p θ)ᶜ : Set α) := fun y =>
    ⟨y.2.val,by
      change ¬ #(Fiber p (p y.2.val))≤θ
      rw [y.2.property]
      exact y.1.property.not_ge⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hxy : x.val=y.val := congrArg (fun z : ((SmallPart p θ)ᶜ : Set α) => z.val) he
    have hij : i=j := Subtype.ext (x.property.symm.trans ((congrArg p hxy).trans y.property))
    subst j
    have h : x=y := Subtype.ext hxy
    subst y
    rfl
  · intro x
    have h : θ<#(Fiber p (p x.val)) := lt_of_not_ge x.property
    exact ⟨⟨⟨p x,h⟩,⟨x,rfl⟩⟩,Subtype.ext rfl⟩

/-- A single balanced involution preserving every labelled block of a
partition into ≤θ blocks, whenever the base cardinal strictly exceeds θ. -/
theorem respecting_balanced (p : α→β) (θ : Cardinal.{u}) (hθ : ℵ₀≤θ) (hb : #β≤θ) (hα : θ<#α) :
    ∃ t : Perm α, Balanced t ∧ Preserves p t := by
  let g := localBalancedPerm p θ hθ
  let t := assemble p g
  have htI := assemble_involutive p g (localBalanced_invol p θ hθ)
  have hc : #(Σ i : LargeLabels p θ, Fiber p i.val)=#α :=
    (Cardinal.mk_congr (largePartEquiv p θ)).trans (largePart_card p θ hb hθ hα)
  let eFix (i : LargeLabels p θ) : Fiber p i.val ≃ Fixed (g i.val) :=
    (Cardinal.eq.mp (localBalanced_big p θ hθ i.val i.property).2.1.symm).some
  let eRep (i : LargeLabels p θ) : Fiber p i.val ≃ Rep (g i.val) :=
    (Cardinal.eq.mp (localBalanced_big p θ hθ i.val i.property).2.2.symm).some
  have hFcard : #(Σ i : LargeLabels p θ, Fixed (g i.val))=#α :=
    (Cardinal.mk_congr (Equiv.sigmaCongrRight eFix).symm).trans hc
  have hRcard : #(Σ i : LargeLabels p θ, Rep (g i.val))=#α :=
    (Cardinal.mk_congr (Equiv.sigmaCongrRight eRep).symm).trans hc
  let f : (Σ i : LargeLabels p θ, Fixed (g i.val)) → Fixed t := fun y =>
    ⟨y.2.val.val,by
      change t y.2.val.val=y.2.val.val
      rw [assemble_on_fiber p g]
      exact congrArg Subtype.val y.2.property⟩
  have hf : Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hxy : x.val.val=y.val.val := congrArg (fun z : Fixed t => z.val) he
    have hij : i=j := Subtype.ext (x.val.property.symm.trans ((congrArg p hxy).trans y.val.property))
    subst j
    have h : x=y := Subtype.ext (Subtype.ext hxy)
    subst y
    rfl
  let m : (Σ i : LargeLabels p θ, Rep (g i.val)) → Moved t := fun y =>
    ⟨y.2.val.val,by
      change t y.2.val.val≠y.2.val.val
      rw [assemble_on_fiber p g]
      intro h
      exact rep_moved y.2.property (Subtype.ext h)⟩
  have hm : Injective m := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hxy : x.val.val=y.val.val := congrArg (fun z : Moved t => z.val) he
    have hij : i=j := Subtype.ext (x.val.property.symm.trans ((congrArg p hxy).trans y.val.property))
    subst j
    have h : x=y := Subtype.ext (Subtype.ext hxy)
    subst y
    rfl
  have htF := mk_le_of_injective hf
  have htM := mk_le_of_injective hm
  rw [hFcard] at htF
  rw [hRcard] at htM
  exact ⟨t,balanced_from_full_moved t htI (hθ.trans hα.le) htF htM,assemble_preserves p g⟩

end Venkataramani

#print axioms Venkataramani.respecting_balanced
