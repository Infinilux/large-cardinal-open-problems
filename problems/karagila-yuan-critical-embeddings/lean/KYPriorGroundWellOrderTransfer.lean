import KYPriorEastonTransport

set_option maxHeartbeats 750000
set_option Elab.async false

/-! The same internal well-ordering principle used by the prior Łoś
argument transfers along the actual relative ultrapower, with no
assumption about ambient wellorders belonging to either ground. -/
namespace KYGroundModel.PriorGroundWellOrderTransfer

open GroundDischarge GroundHS
open KaragilaYuan.InternalLos
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (boundedAll boundedEx realize_boundedAll realize_boundedEx NormalOn)
open KYGroundModel.GroundRelationRecursion (subsetsAt realize_subsetsAt)
open KYGroundModel.PriorEastonTransport
open scoped Classical

universe u
variable {P : Type u} (C : CodedGround P) (M : GroundModelZF C)
local notation "T" => GroundType C

def leastAt {n} (x A R : Fin n) : Formula n :=
  (Formula.mem x A).and (boundedAll A
    (Axioms.disj (.eq 0 x.succ) (pairMemAt R.succ x.succ 0)))

def Least (x A R : T) : Prop :=
  x.val ∈ A.val ∧ ∀ y : T, y.val ∈ A.val → y=x ∨ ZFSet.pair x.val y.val ∈ R.val

include M in
theorem realize_leastAt {n} (x A R : Fin n) (env : Fin n → T) :
    realize GroundMem (leastAt x A R) env ↔ Least C (env x) (env A) (env R) := by
  simp only [leastAt,Least,realize,realize_boundedAll C,Axioms.realize_disj,realize_pairMemAt C M]
  rfl

def uniqueLeastAt {n} (A R : Fin n) : Formula n :=
  .ex ((leastAt 0 A.succ R.succ).and
    (Formula.all ((leastAt 0 A.succ.succ R.succ.succ).imp (.eq 0 1))))

include M in
theorem realize_uniqueLeastAt {n} (A R : Fin n) (env : Fin n → T) :
    realize GroundMem (uniqueLeastAt A R) env ↔ ∃! x : T, Least C x (env A) (env R) := by
  simp only [uniqueLeastAt,realize,realize_leastAt C M,realize_all,realize_imp]
  rfl

def wellOrderingOfAt {n} (B R : Fin n) : Formula n :=
  Formula.all (((subsetsAt 0 B.succ).and (boundedEx 0 (.eq 0 0))).imp
    (uniqueLeastAt 0 R.succ))

include M in
theorem realize_wellOrderingOfAt {n} (B R : Fin n) (env : Fin n → T) :
    realize GroundMem (wellOrderingOfAt B R) env ↔
      ∀ A : T, A.val ⊆ (env B).val → (∃ x : T, x.val ∈ A.val) →
        ∃! x : T, Least C x A (env R) := by
  simp only [wellOrderingOfAt,realize_all,realize_imp,realize,realize_subsetsAt C,
    realize_boundedEx C,realize_uniqueLeastAt C M]
  constructor
  · intro h A hA hNE
    exact h A ⟨hA,hNE.imp (fun _ hx => ⟨hx,trivial⟩)⟩
  · intro h A hA
    exact h A hA.1 (hA.2.imp fun _ hx => hx.1)

def groundWellOrderingSentence : Formula 0 :=
  Formula.all (.ex (wellOrderingOfAt 1 0))

include M in
theorem realize_groundWellOrderingSentence :
    realize GroundMem groundWellOrderingSentence (emptyEnv : Fin 0 → T) ↔ GroundWellOrdering C := by
  simp only [groundWellOrderingSentence,realize_all,realize,realize_wellOrderingOfAt C M,
    GroundWellOrdering,Least]
  rfl

variable {C M}
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

theorem lifted_groundWellOrdering :
    GroundWellOrdering (liftedGround M AC hΩ hΩK hU) := by
  let V₁ := liftedGround M AC hΩ hΩK hU
  let J := j M AC hΩ hΩK hU
  have h := (j_elementary M AC hΩ hΩK hU groundWellOrderingSentence
    (emptyEnv : Fin 0 → GroundType C)).2 ((realize_groundWellOrderingSentence C M).2 AC)
  have he : (fun i : Fin 0 => J (emptyEnv i)) = (emptyEnv : Fin 0 → GroundType V₁) :=
    funext (fun i => Fin.elim0 i)
  rw [he] at h
  exact (realize_groundWellOrderingSentence V₁ (liftedZF M AC hΩ hΩK hU)).1 h

#print axioms lifted_groundWellOrdering
end KYGroundModel.PriorGroundWellOrderTransfer
