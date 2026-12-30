import KYPortableSameHeadActionTableImage
import KYPortableSameHeadBoundedGroup
import KYPortableSameHeadImageSupports
import KYSyntacticLiteralEastonSystem

/-! Final conditional adapter from the genuine source Easton system.
A ground elementary map with the actual first-factor condition equation
and fixed small ordinals supplies the exact image-name diagonal needed
by the source-owned amenability graph. -/

set_option Elab.async false
set_option maxHeartbeats 1750000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation InternalSeed KYGroundModel ZFSyntax
open PortableEaston
open scoped Classical
attribute [local instance] memOrder

universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

include M in
theorem native_system_image_diagonal
    (J : B → A) (ele : InternalSeed.Elementary S R J)
    {D C Cuts κ : B} (sys : ActualSource S N D C Cuts κ)
    (Tail H L : B)
    (fixHead : ∀ p, S p sys.Q → e (J p)=p)
    (fixSmall : ∀ b, S b κ → e (J b)=b)
    (highEntries : ∀ t, S t Tail → ∀ x, S x t → ∃ a n i d b,
      x=PortableCohen.tuple S N a n i d b ∧ ¬ S a κ)
    (fac : LiteralCond S sys.Q × LiteralCond S Tail ≃ LiteralCond S (e (J sys.Q)))
    (literal : ∀ p t, (fac (p,t)).val=union S N p.val t.val)
    (projExact : ∀ (q : LiteralCond S (e (J sys.Q))) p, S (pair S N q.val p) L ↔
      S (fac.symm q).2.val H ∧ p=(fac.symm q).1.val) :
    ∀ g, S g sys.G → DiagonalProjection S N (e (J sys.Q)) sys.Q L (e (J sys.Act)) sys.Act (e (J g)) g := by
  intro g hg
  let zero := InternalOmega.zero S N
  have target := actual_ground_image_actionTable R S M N J ele sys.Act sys.G sys.Q zero sys.actions
  have source := literal_action_total S N sys.conditions sys.groups sys.actions sys.geometry.cutoffs hg
  obtain ⟨β,hβ,hBound⟩ := actual_group_active_bound S N sys.conditions sys.groups sys.geometry.kappaInitial
    sys.geometry.omegaKappa sys.geometry.kappaCut sys.geometry.below hg
  have zeroK : S zero κ := sys.geometry.kappaInitial.1.1 zero (InternalOmega.omega S N)
    (InternalOmega.omega_inductive S N).1 sys.geometry.omegaKappa
  have hSub : sub S β κ := fun a ha => sys.geometry.kappaInitial.1.1 a β ha hβ
  exact actual_ground_image_diagonal R S M N j J ele sys.Q sys.G sys.Act g zero β κ Tail H L
    target source hg fixHead (fixSmall zero zeroK) (fixSmall β hβ) hBound hSub highEntries fac literal projExact

#print axioms native_system_image_diagonal
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

