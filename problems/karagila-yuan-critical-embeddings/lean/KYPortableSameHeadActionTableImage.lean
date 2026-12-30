import KYPortableSameHeadActualDiagonal

/-! The native Easton action table itself is carried to the target by
the ground elementary map. This imports no abstract group action
predicate and constructs no fresh support system. -/

set_option Elab.async false
set_option maxHeartbeats 1850000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax GroundNameAction
open PortableEaston
open scoped Classical

universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S)

def actionTableAt {n : ℕ} (Act G Q z : Fin n) : Formula n :=
  let i (x : Fin n) := x.succ.succ.succ
  Axioms.all (Axioms.all (Axioms.all (Axioms.equiv (innerPairAt (i Act) 2 1 0)
    ((Formula.mem 2 (i G)).and ((Formula.mem 1 (i Q)).and ((Formula.mem 0 (i Q)).and
      (PriorEastonAction.imageAt 2 (i z) 1 0)))))))

theorem realize_actionTableAt {n : ℕ} (Act G Q z : Fin n) (ρ : Fin n → A) :
    realize R (actionTableAt Act G Q z) ρ ↔ ActionTable R M (ρ Act) (ρ G) (ρ Q) (ρ z) := by
  simp only [ActionTable,actionTableAt,Axioms.realize_all,Axioms.realize_equiv,realize,
    PortableMove.realize_condMove R M,realize_conditionImage R M]
  rfl

theorem actual_ground_image_actionTable
    (J : B → A) (ele : InternalSeed.Elementary S R J) (Act G Q z : B)
    (h : ActionTable S N Act G Q z) : ActionTable R M (J Act) (J G) (J Q) (J z) := by
  let φ : Formula 4 := actionTableAt 0 1 2 3
  let ρ : Fin 4 → B := ![Act,G,Q,z]
  exact (realize_actionTableAt R M 0 1 2 3 (J ∘ ρ)).mp
    ((ele φ ρ).mpr ((realize_actionTableAt S N 0 1 2 3 ρ).mpr h))

#print axioms actual_ground_image_actionTable
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

