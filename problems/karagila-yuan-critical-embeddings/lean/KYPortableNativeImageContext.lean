import KYPortableSameHeadCompiled
import KYSyntacticPreparedEndpoint

/-! The recursion tags and omega in the actual native forcing context
are transported automatically by the ground elementary map. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax
open CriticalSentenceParts (emptyAt omegaAt)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (j : A → B) (elem : Elementary R S j)

include elem in
theorem elementary_image_zero : j (InternalOmega.zero R M)=InternalOmega.zero S N := by
  let a := InternalOmega.zero R M
  let ρ : Fin 1 → A := fun _ => a
  have h : realize R (emptyAt 0) ρ := by
    apply (Axioms.realize_all R _ _).2
    intro x
    exact InternalOmega.not_mem_zero R M x
  have hS : realize S (emptyAt 0) (j ∘ ρ) := (elem _ ρ).2 h
  apply ext S N
  intro z
  exact ⟨fun h => ((Axioms.realize_all S _ _).1 hS z h).elim,
    fun h => (InternalOmega.not_mem_zero S N z h).elim⟩

include elem in
theorem elementary_image_succ (a : A) : j (InternalOmega.succ R M a)=InternalOmega.succ S N (j a) := by
  let ρ : Fin 2 → A := ![a,InternalOmega.succ R M a]
  exact (InternalOmega.realize_successorAt S N 0 1 (j ∘ ρ)).1
    ((elem (InternalOmega.successorAt 0 1) ρ).2 ((InternalOmega.realize_successorAt R M 0 1 ρ).2 rfl))

include elem in
theorem elementary_image_omega : j (InternalOmega.omega R M)=InternalOmega.omega S N := by
  let ρ : Fin 1 → A := fun _ => InternalOmega.omega R M
  exact (realize_omegaAt_internal S N 0 (j ∘ ρ)).1
    ((elem (omegaAt 0) ρ).2 ((realize_omegaAt_internal R M 0 ρ).2 rfl))

include elem in
theorem native_context_image (Q G I C Act : A) :
    j ∘ nativeValues R M Q G I C Act = nativeValues S N (j Q) (j G) (j I) (j C) (j Act) := by
  have z := elementary_image_zero R M S N j elem
  have o := (elementary_image_succ R M S N j elem (InternalOmega.zero R M)).trans
    (congrArg (InternalOmega.succ S N) z)
  have t := (elementary_image_succ R M S N j elem (InternalOmega.succ R M (InternalOmega.zero R M))).trans
    (congrArg (InternalOmega.succ S N) o)
  funext i
  fin_cases i <;> first | rfl | exact z | exact o | exact t

#print axioms native_context_image
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
