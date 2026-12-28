import KYPortableSameHeadDiagonal

/-! Only the active-coordinate bound, not the whole sparse row group
code, needs to be fixed by the ground lift to make the high action
trivial. The bound is a pure formula and transports along j. -/

set_option Elab.async false
set_option maxHeartbeats 1600000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalZF InternalFoundation InternalSeed KYGroundModel ZFSyntax GroundNameAction GroundHS
open PortableEaston
open scoped Classical

universe u v
variable {A : Type u} {B : Type v}
variable (R : A → A → Prop) (S : B → B → Prop)
variable (M : WModelOfZF R) (N : WModelOfZF S) (j : EndExtension R S)
local notation "e" => j.map

def ActiveBelow (g β : A) : Prop := ∀ a, Active R M g a → R a β

def activeAt {n : ℕ} (g a : Fin n) : Formula n :=
  .ex (pairMemAt g.succ a.succ 0)

theorem realize_activeAt {n : ℕ} (g a : Fin n) (ρ : Fin n → A) :
    realize R (activeAt g a) ρ ↔ Active R M (ρ g) (ρ a) := by
  simp only [activeAt,realize,realize_pairMemAt_any R M,Active]
  rfl

def activeBelowAt {n : ℕ} (g β : Fin n) : Formula n :=
  Axioms.all (Axioms.imp (activeAt g.succ 0) (.mem 0 β.succ))

theorem realize_activeBelowAt {n : ℕ} (g β : Fin n) (ρ : Fin n → A) :
    realize R (activeBelowAt g β) ρ ↔ ActiveBelow R M (ρ g) (ρ β) := by
  simp only [activeBelowAt,Axioms.realize_all,Axioms.realize_imp,realize_activeAt R M,realize,ActiveBelow]
  rfl

theorem end_activeBelow_iff (g β : A) :
    ActiveBelow S N (e g) (e β) ↔ ActiveBelow R M g β := by
  constructor
  · intro h a ⟨t,ht⟩
    exact (j.mem_iff _ _).mp (h (e a) ⟨e t,(j.edge_iff R S M N _ _ _).mpr ht⟩)
  · rintro h b ⟨t,ht⟩
    obtain ⟨a,t',ea,_,hP⟩ := end_pair_children R S M N j g ht
    exact ea ▸ (j.mem_iff _ _).mpr (h a ⟨t',hP⟩)

include M in
theorem ground_image_active_bound (J : B → A) (ele : InternalSeed.Elementary S R J)
    (g β : B) (fix : e (J β)=β) (h : ActiveBelow S N g β) :
    ActiveBelow S N (e (J g)) β := by
  let φ : Formula 2 := activeBelowAt 0 1
  let ρ : Fin 2 → B := ![g,β]
  have im := (realize_activeBelowAt R M 0 1 (J ∘ ρ)).mp
    ((ele φ ρ).mpr ((realize_activeBelowAt S N 0 1 ρ).mpr h))
  exact fix ▸ (end_activeBelow_iff R S M N j (J g) (J β)).mpr im

include M in
theorem ground_image_condition_move (J : B → A) (ele : InternalSeed.Elementary S R J)
    (Act g p q : B) :
    PortableMove.CondMove S N (e (J Act)) (e (J g)) (e (J p)) (e (J q)) ↔
      PortableMove.CondMove S N Act g p q := by
  let φ : Formula 4 := innerPairAt 0 1 2 3
  let ρ : Fin 4 → B := ![Act,g,p,q]
  exact (end_conditionMove R S M N j (J Act) (J g) (J p) (J q)).trans
    ((PortableMove.realize_condMove R M 0 1 2 3 (J ∘ ρ)).symm.trans
      ((ele φ ρ).trans (PortableMove.realize_condMove S N 0 1 2 3 ρ)))

include M in
theorem actual_group_image_fixes_high (J : B → A) (ele : InternalSeed.Elementary S R J)
    (g z β κ t : B) (fix : e (J β)=β) (h : ActiveBelow S N g β) (hβ : sub S β κ)
    (high : ∀ x, S x t → ∃ a n i d b,
      x=PortableCohen.tuple S N a n i d b ∧ ¬ S a κ) :
    ConditionImage S N (e (J g)) z t t :=
  fixed_high_at_cut S N (e (J g)) z t κ
    (fun a ha => hβ a (ground_image_active_bound R S M N j J ele g β fix h a ha)) high

#print axioms ground_image_active_bound
#print axioms actual_group_image_fixes_high

end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

