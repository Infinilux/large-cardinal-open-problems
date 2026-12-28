import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic

namespace Venkataramani
open Equiv Function Set Classical Cardinal
open scoped Cardinal
universe u
variable {α : Type u}

/-- A representative and integer coordinate on each full orbit of a
permutation. Infinite orbits need not be truncated. -/
noncomputable def orbitRep (g : Perm α) (x : α) : α :=
  Quotient.out (⟦x⟧ : Quotient (Equiv.Perm.SameCycle.setoid g))

theorem orbitRep_cycle (g : Perm α) (x : α) : g.SameCycle (orbitRep g x) x := by
  exact Quotient.exact (Quotient.out_eq (⟦x⟧ : Quotient (Equiv.Perm.SameCycle.setoid g)))

theorem orbitRep_eq {g : Perm α} {x y : α} (h : g.SameCycle x y) : orbitRep g x=orbitRep g y :=
  congrArg Quotient.out (Quotient.sound h)

noncomputable def orbitCoord (g : Perm α) (x : α) : ℤ := (orbitRep_cycle g x).choose

theorem orbitCoord_spec (g : Perm α) (x : α) : (g^orbitCoord g x) (orbitRep g x)=x :=
  (orbitRep_cycle g x).choose_spec

noncomputable def reflection (g : Perm α) (x : α) : α :=
  (g^(-orbitCoord g x)) (orbitRep g x)

theorem zpow_eq_reverse {g : Perm α} {x : α} {i j : ℤ} (h : (g^i) x=(g^j) x) :
    (g^(-i)) x=(g^(-j)) x := by
  have h1 := congrArg (fun y => (g^(-i)) y) h
  have h2 := congrArg (fun y => (g^(-j)) y) h1
  simp only [← Perm.mul_apply, ← zpow_add] at h2
  rw [show -j + (-i + i)= -j by ring,show -j + (-i + j)= -i by ring] at h2
  exact h2.symm

theorem reflection_at_zpow (g : Perm α) (x : α) (n : ℤ) :
    reflection g ((g^n) (orbitRep g x)) = (g^(-n)) (orbitRep g x) := by
  let y := (g^n) (orbitRep g x)
  have hy : g.SameCycle x y := (orbitRep_cycle g x).symm.trans ⟨n,rfl⟩
  have he := orbitRep_eq hy
  change reflection g y = (g^(-n)) (orbitRep g x)
  unfold reflection
  rw [← he]
  apply zpow_eq_reverse
  rw [he,orbitCoord_spec,←he]

theorem reflection_inv (g : Perm α) : Involutive (reflection g) := by
  intro x
  change reflection g ((g^(-orbitCoord g x)) (orbitRep g x))=x
  rw [reflection_at_zpow,neg_neg,orbitCoord_spec]

theorem reflection_twisted (g : Perm α) (x : α) : reflection g (g x)=g⁻¹ (reflection g x) := by
  have hx : g x = (g^(1+orbitCoord g x)) (orbitRep g x) := by
    rw [zpow_add,zpow_one,Perm.mul_apply,orbitCoord_spec]
  conv_lhs => rw [hx,reflection_at_zpow]
  unfold reflection
  rw [← zpow_neg_one,← Perm.mul_apply,← zpow_add]
  congr 2
  ring

/-- Every permutation, including permutations with infinitely many
infinite cycles, is a product of two involutions. -/
theorem two_involutions (g : Perm α) : ∃ a b : Perm α, Involutive a ∧ Involutive b ∧ g=a*b := by
  let b := (reflection_inv g).toPerm _
  let a := g*b
  have hb : Involutive b := reflection_inv g
  have ha : Involutive a := by
    intro x
    change g (reflection g (g (reflection g x)))=x
    rw [reflection_twisted,reflection_inv]
    exact g.apply_symm_apply _
  refine ⟨a,b,ha,hb,?_⟩
  ext x
  change g x=g (b (b x))
  rw [hb]

end Venkataramani

#print axioms Venkataramani.two_involutions
