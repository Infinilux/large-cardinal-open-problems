import KYPortableNativeTargetChecks
import KYPortableNativeImageContext

/-! The actual source maximum becomes a true target maximum. Its
full-group invariance, including groups outside j's pointwise range,
is transferred by one fixed membership formula. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail
open InternalLos InternalZF InternalSeed
open KYGroundModel ZFSyntax GroundNameAction
open PortableEaston
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1100000
noncomputable section

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (j : A → B)
variable (elem : Elementary R S j)

include elem in
theorem all_fixes_top_image (G Act top : A)
    (fixed : ∀ g, R g G → PortableMove.CondMove R M Act g top top) :
    ∀ g, S g (j G) → PortableMove.CondMove S N (j Act) g (j top) (j top) := by
  let φ : Formula 4 := innerPairAt 2 0 3 3
  let ρ : Fin 3 → A := ![G,Act,top]
  have hR : realize R (UltrapowerSentence.boundedAll 0 φ) ρ :=
    (realize_boundedAll_any R 0 φ ρ).2 (fun x hx =>
      (PortableMove.realize_condMove R M 2 0 3 3 (extend x ρ)).2 (fixed x hx))
  have hS := (realize_boundedAll_any S 0 φ (j ∘ ρ)).1
    ((elem (UltrapowerSentence.boundedAll 0 φ) ρ).2 hR)
  exact fun g hg => (PortableMove.realize_condMove S N 2 0 3 3 (extend g (j ∘ ρ))).1 (hS g hg)

variable {D CC Cuts K : A} (A₀ : ActualSource R M D CC Cuts K)

def actual_image_top :
    Cond S nativeLanguage (nativeValues S N (j A₀.Q) (j A₀.G) (j (InternalOmega.omega R M))
      (j A₀.Inc) (j A₀.Act)) :=
  ⟨j (InternalOmega.zero R M),
    (mem_map R S j elem _ _).2 (ActualSource.bucketActions R M A₀).topCondition⟩

theorem actual_image_top_largest
    (p : Cond S nativeLanguage (nativeValues S N (j A₀.Q) (j A₀.G) (j (InternalOmega.omega R M))
      (j A₀.Inc) (j A₀.Act))) :
    le S p.val (actual_image_top R M S N j elem A₀).val := by
  intro x hx
  have eq := elementary_image_zero R M S N j elem
  exact (InternalOmega.not_mem_zero S N x (eq ▸ hx)).elim

include elem in
theorem actual_image_top_fixed :
    ∀ g, S g (j A₀.G) → PortableMove.CondMove S N (j A₀.Act) g
      (j (InternalOmega.zero R M)) (j (InternalOmega.zero R M)) :=
  all_fixes_top_image R M S N j elem A₀.G A₀.Act _
    (ActualSource.bucketActions R M A₀).topFixed

theorem exists_actual_image_checks :
    ∃ ck : B → HSCode S nativeLanguage
      (nativeValues S N (j A₀.Q) (j A₀.G) (j (InternalOmega.omega R M)) (j A₀.Inc) (j A₀.Act)),
        ∀ a, PortableCheck.Check S (actual_image_top R M S N j elem A₀).val a (ck a).val := by
  let sup := (ActualSource.bucketActions R M A₀).nonempty.choose
  have hin : S (j sup) (j (InternalOmega.omega R M)) :=
    (mem_map R S j elem _ _).2 (ActualSource.bucketActions R M A₀).nonempty.choose_spec
  exact exists_literal_target_checks S N (j A₀.Q) (j A₀.G) (j (InternalOmega.omega R M))
    (j A₀.Inc) (j A₀.Act) (actual_image_top R M S N j elem A₀) (j sup) hin
    (actual_image_top_fixed R M S N j elem A₀)

#print axioms actual_image_top_largest
#print axioms exists_actual_image_checks
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

