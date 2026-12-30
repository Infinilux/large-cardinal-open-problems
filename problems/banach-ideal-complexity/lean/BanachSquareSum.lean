import SeminormSquareSum
import Mathlib.Analysis.Normed.Module.Completion
set_option autoImplicit false
namespace BanachIdeal
open Set UniformSpace
universe u v

/-- Source Definition 2.2: a predicate on sets is represented by bounded finite
subsums of a real Banach-space sequence. Universes permit arbitrary input spaces. -/
def BRepresentable (I : Set ℕ → Prop) : Prop :=
  ∃ E : Type u, ∃ G : NormedAddCommGroup E,
    let _ := G
    ∃ _ : NormedSpace ℝ E, CompleteSpace E ∧
      ∃ x : ℕ → E, ∀ A, I A ↔ BMember x A

/-- Source square sum: sets equal to a union of members of the two ideals. -/
def Square (I J : Set ℕ → Prop) (A : Set ℕ) : Prop :=
  ∃ B C : Set ℕ, A = B ∪ C ∧ I B ∧ J C

/-- Every seminorm on the real finitely supported coefficient space is realized
by its canonical basis in the actual separated Banach completion.
It need not be positive definite before completion. -/
theorem seminorm_BRepresentable (p : Seminorm ℝ C00) :
    BRepresentable.{0} (SMember p) := by
  let _ : SeminormedAddCommGroup C00 :=
    AddGroupSeminorm.toSeminormedAddCommGroup p.toAddGroupSeminorm
  let _ : NormedSpace ℝ C00 := ⟨fun r a => le_of_eq (map_smul_eq_mul p r a)⟩
  let z (i : ℕ) : Completion C00 := (Finsupp.single i (1 : ℝ) : C00)
  refine ⟨Completion C00,inferInstance,inferInstance,inferInstance,z,?_⟩
  intro A
  have hEq (F : Finset ℕ) : ‖∑ i ∈ F, z i‖ = p (ind F) := by
    have hsum : (∑ i ∈ F, z i) = ((ind F : C00) : Completion C00) := by
      change _ = ((∑ i ∈ F, Finsupp.single i (1 : ℝ) : C00) : Completion C00)
      exact (map_sum (UniformSpace.Completion.toComplₗᵢ : C00 →ₗᵢ[ℝ] Completion C00) _ _).symm
    rw [hsum,UniformSpace.Completion.norm_coe]
    rfl
  unfold SMember BMember
  simp_rw [hEq]

/-- Full López-Abad–Olmos-Prieto–Uzcátegui Question 5.27, using actual
Banach space representations, with no assumptions about the ideals beyond
being B-representable. The output space is always a small real Banach space. -/
theorem question527 (I J : Set ℕ → Prop) (hI : BRepresentable.{u} I)
    (hJ : BRepresentable.{v} J) :
    BRepresentable.{0} (Square I J) := by
  rcases hI with ⟨E,GE,VE,_,x,hx⟩
  rcases hJ with ⟨F,GF,VF,_,y,hy⟩
  let _ := GE
  let _ := VE
  let _ := GF
  let _ := VF
  let p := uSem x
  let q := uSem y
  have hp : CoordinateMonotone p := uSem_mono x
  have hq : CoordinateMonotone q := uSem_mono y
  have hrew : Square I J = SMember (p ⊓ q) := by
    funext A
    apply propext
    rw [SMember_inf_iff_square p q hp hq]
    unfold Square SSquare p q
    simp_rw [uSem_iff_BMember,← hx,← hy]
  rw [hrew]
  exact seminorm_BRepresentable _

/-- A direct version with any two represented sequences of any universes. -/
theorem question527_sequences {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (x : ℕ → E) (y : ℕ → F) :
    BRepresentable.{0} (Square (BMember x) (BMember y)) :=
  question527 _ _ ⟨E,inferInstance,inferInstance,inferInstance,x,fun _ => Iff.rfl⟩
    ⟨F,inferInstance,inferInstance,inferInstance,y,fun _ => Iff.rfl⟩

end BanachIdeal

#print axioms BanachIdeal.question527
#print axioms BanachIdeal.question527_sequences
