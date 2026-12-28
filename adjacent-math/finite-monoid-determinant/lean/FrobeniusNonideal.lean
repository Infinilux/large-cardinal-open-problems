import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

/-!
Shahzamanian, arXiv:2612.27017v1, Open Problem 3.10.
Exact finite witness from the existing 13-element monoid paper proof.
The contracted algebra basis consists of the 12 nonzero monoid elements;
Gram entries are computed from the same multiplication, not assumed.
-/
namespace FrobeniusNonideal
inductive Element where
  | z | e | g | a0 | a1 | b0 | b1 | c0 | c1 | h | u | v | t
  deriving DecidableEq, Repr

open Element
open scoped Matrix

instance : Fintype Element where
  elems := {z,e,g,a0,a1,b0,b1,c0,c1,h,u,v,t}
  complete x := by cases x <;> simp

def mult : Element → Element → Element
  | .z, .z => .z
  | .z, .e => .z
  | .z, .g => .z
  | .z, .a0 => .z
  | .z, .a1 => .z
  | .z, .b0 => .z
  | .z, .b1 => .z
  | .z, .c0 => .z
  | .z, .c1 => .z
  | .z, .h => .z
  | .z, .u => .z
  | .z, .v => .z
  | .z, .t => .z
  | .e, .z => .z
  | .e, .e => .e
  | .e, .g => .g
  | .e, .a0 => .a0
  | .e, .a1 => .a1
  | .e, .b0 => .b0
  | .e, .b1 => .b1
  | .e, .c0 => .c0
  | .e, .c1 => .c1
  | .e, .h => .h
  | .e, .u => .u
  | .e, .v => .v
  | .e, .t => .t
  | .g, .z => .z
  | .g, .e => .g
  | .g, .g => .e
  | .g, .a0 => .a0
  | .g, .a1 => .a1
  | .g, .b0 => .b1
  | .g, .b1 => .b0
  | .g, .c0 => .c1
  | .g, .c1 => .c0
  | .g, .h => .h
  | .g, .u => .u
  | .g, .v => .v
  | .g, .t => .t
  | .a0, .z => .z
  | .a0, .e => .a0
  | .a0, .g => .a1
  | .a0, .a0 => .z
  | .a0, .a1 => .z
  | .a0, .b0 => .t
  | .a0, .b1 => .z
  | .a0, .c0 => .z
  | .a0, .c1 => .z
  | .a0, .h => .u
  | .a0, .u => .z
  | .a0, .v => .t
  | .a0, .t => .z
  | .a1, .z => .z
  | .a1, .e => .a1
  | .a1, .g => .a0
  | .a1, .a0 => .z
  | .a1, .a1 => .z
  | .a1, .b0 => .z
  | .a1, .b1 => .t
  | .a1, .c0 => .z
  | .a1, .c1 => .z
  | .a1, .h => .u
  | .a1, .u => .z
  | .a1, .v => .t
  | .a1, .t => .z
  | .b0, .z => .z
  | .b0, .e => .b0
  | .b0, .g => .b0
  | .b0, .a0 => .c0
  | .b0, .a1 => .c1
  | .b0, .b0 => .z
  | .b0, .b1 => .z
  | .b0, .c0 => .z
  | .b0, .c1 => .z
  | .b0, .h => .z
  | .b0, .u => .t
  | .b0, .v => .z
  | .b0, .t => .z
  | .b1, .z => .z
  | .b1, .e => .b1
  | .b1, .g => .b1
  | .b1, .a0 => .c1
  | .b1, .a1 => .c0
  | .b1, .b0 => .z
  | .b1, .b1 => .z
  | .b1, .c0 => .z
  | .b1, .c1 => .z
  | .b1, .h => .z
  | .b1, .u => .t
  | .b1, .v => .z
  | .b1, .t => .z
  | .c0, .z => .z
  | .c0, .e => .c0
  | .c0, .g => .c1
  | .c0, .a0 => .z
  | .c0, .a1 => .z
  | .c0, .b0 => .z
  | .c0, .b1 => .z
  | .c0, .c0 => .z
  | .c0, .c1 => .z
  | .c0, .h => .t
  | .c0, .u => .z
  | .c0, .v => .z
  | .c0, .t => .z
  | .c1, .z => .z
  | .c1, .e => .c1
  | .c1, .g => .c0
  | .c1, .a0 => .z
  | .c1, .a1 => .z
  | .c1, .b0 => .z
  | .c1, .b1 => .z
  | .c1, .c0 => .z
  | .c1, .c1 => .z
  | .c1, .h => .t
  | .c1, .u => .z
  | .c1, .v => .z
  | .c1, .t => .z
  | .h, .z => .z
  | .h, .e => .h
  | .h, .g => .h
  | .h, .a0 => .z
  | .h, .a1 => .z
  | .h, .b0 => .v
  | .h, .b1 => .v
  | .h, .c0 => .t
  | .h, .c1 => .t
  | .h, .h => .z
  | .h, .u => .z
  | .h, .v => .z
  | .h, .t => .z
  | .u, .z => .z
  | .u, .e => .u
  | .u, .g => .u
  | .u, .a0 => .z
  | .u, .a1 => .z
  | .u, .b0 => .t
  | .u, .b1 => .t
  | .u, .c0 => .z
  | .u, .c1 => .z
  | .u, .h => .z
  | .u, .u => .z
  | .u, .v => .z
  | .u, .t => .z
  | .v, .z => .z
  | .v, .e => .v
  | .v, .g => .v
  | .v, .a0 => .t
  | .v, .a1 => .t
  | .v, .b0 => .z
  | .v, .b1 => .z
  | .v, .c0 => .z
  | .v, .c1 => .z
  | .v, .h => .z
  | .v, .u => .z
  | .v, .v => .z
  | .v, .t => .z
  | .t, .z => .z
  | .t, .e => .t
  | .t, .g => .t
  | .t, .a0 => .z
  | .t, .a1 => .z
  | .t, .b0 => .z
  | .t, .b1 => .z
  | .t, .c0 => .z
  | .t, .c1 => .z
  | .t, .h => .z
  | .t, .u => .z
  | .t, .v => .z
  | .t, .t => .z

instance : MonoidWithZero Element where
  one := e
  zero := z
  mul := mult
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide

def unitGroup (x : Element) : Prop := ∃ y : Element, x * y = 1 ∧ y * x = 1

theorem units_exact : ∀ x, unitGroup x ↔ x = e ∨ x = g := by
  unfold unitGroup
  decide

def nilPart (x : Element) : Prop := x ≠ e ∧ x ≠ g

theorem nil_ideal_left : ∀ x y, nilPart y → nilPart (x * y) := by
  unfold nilPart
  decide

theorem nil_ideal_right : ∀ x y, nilPart x → nilPart (x * y) := by
  unfold nilPart
  decide

theorem nilpotent_four : ∀ x y a b : Element,
    nilPart x → nilPart y → nilPart a → nilPart b → ((x*y)*a)*b = 0 := by
  unfold nilPart
  decide

theorem all_idempotents_central : ∀ x : Element, x*x=x → ∀ y : Element, x*y=y*x := by
  decide

theorem units_commute : ∀ x y : Element, unitGroup x → unitGroup y → x*y=y*x := by
  unfold unitGroup
  decide

/-- Nontrivial character of C₂: χ(g)=-1, χ(e)=1.
The Iχ condition in this example is exactly the presence of g in the
left stabilizer, since the nontrivial character is faithful. -/
def Iχ (x : Element) : Prop := g*x=x

theorem nonideal_character : ∃ x y : Element, Iχ x ∧ ¬ Iχ (y*x) :=
  ⟨a0,b0,by unfold Iχ; decide,by unfold Iχ; decide⟩

noncomputable def unitChar (x : Element) : ℂ :=
  if x = g then -1 else 1

theorem explicit_nontrivial_character :
    unitChar e = 1 ∧ unitChar g ≠ 1 ∧
    (∀ x, unitGroup x → unitChar x ≠ 0) ∧
    (∀ x y, unitGroup x → unitGroup y → unitChar (x*y) = unitChar x * unitChar y) := by
  refine ⟨by norm_num [unitChar], by norm_num [unitChar], ?_, ?_⟩
  · intro x hx
    rcases (units_exact x).1 hx with rfl | rfl <;> norm_num [unitChar]
  · intro x y hx hy
    rcases (units_exact x).1 hx with rfl | rfl <;>
      rcases (units_exact y).1 hy with rfl | rfl <;>
      change unitChar (mult _ _) = _ <;> norm_num [unitChar, mult]

/-- Actual source definition: the left stabilizer of x in the units
is not contained in the kernel of this nontrivial character. -/
theorem Iχ_source_definition (x : Element) :
    Iχ x ↔ ∃ y : Element, unitGroup y ∧ y*x=x ∧ unitChar y ≠ 1 := by
  constructor
  · intro hx
    exact ⟨g, (units_exact g).2 (Or.inr rfl), hx,
      explicit_nontrivial_character.2.1⟩
  · rintro ⟨y,hy,hfix,hker⟩
    rcases (units_exact y).1 hy with rfl | rfl
    · exact False.elim (hker explicit_nontrivial_character.1)
    · exact hfix


/-- Enumeration of the contracted monoid basis (the zero element is excluded). -/
def basisElem : Fin 12 → Element := ![e,g,a0,a1,b0,b1,c0,c1,h,u,v,t]

theorem basis_exact : (Function.Injective basisElem) ∧
    (∀ x : Element, x ≠ z ↔ ∃ i : Fin 12, basisElem i = x) := by
  unfold Function.Injective
  decide

def weightInt (x : Element) : ℤ := if x = c0 ∨ x = t then 1 else 0

def gramZ : Matrix (Fin 12) (Fin 12) ℤ := fun i j =>
  weightInt (basisElem i * basisElem j)

/-- Twice the inverse, an integer certificate; checked entrywise below. -/
def twiceInv : Matrix (Fin 12) (Fin 12) ℤ := ![
  ![0,0,0,0,0,0,1,-1,0,0,0,1],
  ![0,0,0,0,0,0,-1,1,0,0,0,1],
  ![0,0,0,0,1,-1,0,0,0,0,1,0],
  ![0,0,0,0,-1,1,0,0,0,0,1,0],
  ![0,0,1,-1,0,0,0,0,0,1,0,0],
  ![0,0,-1,1,0,0,0,0,0,1,0,0],
  ![1,-1,0,0,0,0,0,0,1,0,0,0],
  ![-1,1,0,0,0,0,0,0,1,0,0,0],
  ![0,0,0,0,0,0,1,1,0,0,0,-1],
  ![0,0,0,0,1,1,0,0,0,0,-1,0],
  ![0,0,1,1,0,0,0,0,0,-1,0,0],
  ![1,1,0,0,0,0,0,0,-1,0,0,0]
]

theorem gram_certificate : gramZ * twiceInv = (2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  ext i j
  revert i j
  decide

theorem gramZ_det_nonzero : gramZ.det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det gram_certificate
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_smul, Matrix.det_one] at h
  norm_num at h

noncomputable def gramC : Matrix (Fin 12) (Fin 12) ℂ :=
  gramZ.map (Int.castRingHom ℂ)

theorem gramC_det_nonzero : gramC.det ≠ 0 := by
  change ((Int.castRingHom ℂ).mapMatrix gramZ).det ≠ 0
  rw [← (Int.castRingHom ℂ).map_det]
  exact Int.cast_ne_zero.mpr gramZ_det_nonzero

/-- Multiplication in the contracted monoid algebra on its 12 basis vectors.
Products equal to the monoid zero contribute no coefficient. -/
noncomputable def contractedMul (x y : Fin 12 → ℂ) : Fin 12 → ℂ :=
  fun k => ∑ i : Fin 12, ∑ j : Fin 12,
    if basisElem i * basisElem j = basisElem k then x i * y j else 0

noncomputable def weightLin (x : Fin 12 → ℂ) : ℂ :=
  ∑ k : Fin 12, (weightInt (basisElem k) : ℂ) * x k

/-- A matrix coefficient of λ on a product, in the actual basis. -/
theorem coefficient_formula (i j : Fin 12) :
    (∑ k : Fin 12, if basisElem i * basisElem j = basisElem k
      then weightInt (basisElem k) else (0 : ℤ)) = gramZ i j := by
  classical
  by_cases hz : basisElem i * basisElem j = z
  · have hzero : (∑ k : Fin 12, if basisElem i * basisElem j = basisElem k
        then weightInt (basisElem k) else (0 : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hn : basisElem k ≠ z :=
        (basis_exact.2 (basisElem k)).2 ⟨k, rfl⟩
      rw [ite_eq_right (fun h => hn (h.symm.trans hz))]
    rw [hzero]
    simp [gramZ, hz, weightInt]
  · obtain ⟨k, hk⟩ := (basis_exact.2 (basisElem i * basisElem j)).1 hz
    rw [Finset.sum_eq_single k]
    · simp [hk, gramZ]
    · intro b hb hbk
      apply ite_eq_right
      intro h
      apply hbk
      exact basis_exact.1 (h.symm.trans hk.symm)
    · simp

theorem contracted_pairing (x y : Fin 12 → ℂ) :
    weightLin (contractedMul x y) = x ⬝ᵥ gramC *ᵥ y := by
  classical
  unfold weightLin contractedMul Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have h : (∑ k : Fin 12, if basisElem i * basisElem j = basisElem k
      then (weightInt (basisElem k) : ℂ) else 0) = gramC i j := by
    change (∑ k : Fin 12, if basisElem i * basisElem j = basisElem k
      then (weightInt (basisElem k) : ℂ) else 0) = (gramZ i j : ℂ)
    exact_mod_cast coefficient_formula i j
  rw [← h, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  split <;> simp_all [mul_assoc, mul_comm]

/-- The precise Frobenius witness: nondegenerate λ(xy) on the contracted
algebra, together with the source's monoid and Iχ hypotheses. -/
theorem problem_3_10_counterexample :
    (∀ x, unitGroup x ↔ x = e ∨ x = g) ∧
    (∀ x y, unitGroup x → unitGroup y → x*y=y*x) ∧
    (∀ x y, nilPart y → nilPart (x*y)) ∧
    (∀ x y, nilPart x → nilPart (x*y)) ∧
    (∀ x y a b : Element, nilPart x → nilPart y → nilPart a → nilPart b →
      ((x*y)*a)*b = 0) ∧
    (∀ x : Element, x*x=x → ∀ y : Element, x*y=y*x) ∧
    (∀ x : Fin 12 → ℂ, (∀ y, weightLin (contractedMul x y) = 0) → x = 0) ∧
    (∀ y : Fin 12 → ℂ, (∀ x, weightLin (contractedMul x y) = 0) → y = 0) ∧
    (∃ x y : Element, Iχ x ∧ ¬ Iχ (y*x)) := by
  have hnd : gramC.Nondegenerate := Matrix.nondegenerate_of_det_ne_zero gramC_det_nonzero
  rw [Matrix.nondegenerate_def] at hnd
  refine ⟨units_exact, units_commute, nil_ideal_left, nil_ideal_right,
    nilpotent_four, all_idempotents_central, ?_, ?_, nonideal_character⟩
  · intro x hx
    apply hnd.1 x
    intro y
    rw [← contracted_pairing]
    exact hx y
  · intro y hy
    apply hnd.2 y
    intro x
    rw [← contracted_pairing]
    exact hy x

#print axioms problem_3_10_counterexample
#print axioms explicit_nontrivial_character
#print axioms Iχ_source_definition
end FrobeniusNonideal
