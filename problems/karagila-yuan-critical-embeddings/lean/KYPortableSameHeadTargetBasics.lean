import KYPortableActualImageChecks
import KYPortableSameHeadLift

/-! The target ZF axioms and the genuine target top come from the
already constructed elementary lift and paired generic. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed KYGroundModel ZFSyntax
open KYForcingNames.Atomic (GenericOver)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 650000

universe u v w x
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (S : B → B → Prop)

theorem target_ZF_of_elementary (M : WModelOfZF R) (j : A → B)
    (h : Elementary R S j) : WModelOfZF S := by
  intro φ hφ
  have hp := (h φ Axioms.emptyEnv).2 (M _ hφ)
  have eq : j ∘ Axioms.emptyEnv = Axioms.emptyEnv := funext fun i => i.elim0
  exact eq ▸ hp

variable {P : Type u} {T : Type v} {X : Type w} {Y : Type x} [Preorder P] [Preorder T]

theorem sameHead_target_ZF
    (B : Frame P X) (BQ : Frame (P × T) Y) (F : Set P) (H : Set T)
    (f : GenericOver (obligations B) F) (g : GenericOver (obligations BQ) (F ×ˢ H))
    (L : SameHeadLift B BQ F H) (M : WModelOfZF (genericMem B F f)) :
    WModelOfZF (genericMem BQ (F ×ˢ H) g) :=
  target_ZF_of_elementary (genericMem B F f) (genericMem BQ (F ×ˢ H) g) M
    (actualLiftQuotient B BQ F H f g L) (exact_elementary_lift B BQ F H f g L)

theorem top_preimage_in_same_filter (e : P ≃o T) {E : Set (Set P)} {F : Set P}
    (g : GenericOver E F) (top : T) (largest : ∀ p, p≤top) : e.symm top∈F := by
  obtain ⟨p,hp⟩ := g.nonempty
  apply g.up hp
  apply (e.le_iff_le).1
  rw [e.apply_symm_apply]
  exact largest (e p)

#print axioms sameHead_target_ZF
#print axioms top_preimage_in_same_filter
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

