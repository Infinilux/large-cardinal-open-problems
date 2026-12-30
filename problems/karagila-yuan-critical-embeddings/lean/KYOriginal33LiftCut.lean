import KYOriginal33HierarchyBounds
import KYSyntacticEndExtension
import KYSyntacticSourceOrdinal

/-! An amenable lift with exact seed cut fixes all ordinals below κ
as literal same-model objects. Its restrictions are owned by the model.
This is separate from producing an internally coded Tarski certificate. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalZF

open InternalLos InternalSeed KYGroundModel ZFSyntax GroundHS GroundDischarge
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 680000
universe u v

variable {A : Type u} {B : Type v} (R : A → A → Prop) (M : WModelOfZF R)
variable (S : B → B → Prop) (N : WModelOfZF S) (E : EndExtension S R) (j : A → B)

include N in
theorem owned_lift_fixes_literal_cut (elem : Elementary R S j) {κ : A}
    (hκ : CodedOrdinal R κ) {σ : B} (inside : S σ (j κ))
    (cut : ∀ y, S y σ ↔ ∃ x, R x κ ∧ y=j x)
    (images : ∀ D : A, ∃ L, ∀ a b, InternalSeed.Edge R M L a b ↔ R a D ∧ b=E.map (j a)) :
    (∀ a, R a κ → E.map (j a)=a) ∧ E.map σ=κ ∧ R κ (E.map (j κ)) := by
  have ordJ : CodedOrdinal S (j κ) :=
    (realize_ordinalAt_internal S N 0 (fun _ : Fin 1 => j κ)).1
      ((elem (CriticalSentenceParts.ordinalAt 0) (fun _ : Fin 1 => κ)).2
        ((realize_ordinalAt_internal R M 0 (fun _ : Fin 1 => κ)).2 hκ))
  have seedOrd := CodedOrdinal.member S N ordJ inside
  have small (a : A) (ha : R a κ) (x : B) (hx : S x (j a)) :
      ∃ b, R b a ∧ x=j b := by
    have ha' : S (j a) σ := (cut (j a)).2 ⟨a,ha,rfl⟩
    obtain ⟨b,_,rfl⟩ := (cut x).1 (seedOrd.1 x (j a) hx ha')
    exact ⟨b,(mem_map R S j elem b a).1 hx,rfl⟩
  obtain ⟨G,hG⟩ := images κ
  let P (a : A) := InternalSeed.Edge R M G a a
  have bad : Def R (fun a => ¬ P a) :=
    ⟨1,.not (pairMemAt 1 0 0),![G],by
      intro a
      simp only [P,realize,realize_pairMemAt_any R M]
      rfl⟩
  have hP : ∀ a, R a κ → P a := by
    apply inductionOn_def R M (membership_setWF R M κ) bad
    intro a ha ih
    have eq : E.map (j a)=a := by
      apply ext R M
      intro w
      constructor
      · intro hw
        obtain ⟨y,hy,rfl⟩ := E.lift_member (j a) w hw
        obtain ⟨b,hb,rfl⟩ := small a ha y hy
        have he := ((hG b b).1 (ih b (hκ.1 b a hb ha) hb)).2
        exact he ▸ hb
      · intro hw
        have he := ((hG w w).1 (ih w (hκ.1 w a hw ha) hw)).2
        have hm : S (j w) (j a) := (mem_map R S j elem w a).2 hw
        exact he.symm ▸ (E.mem_iff (j w) (j a)).2 hm
    exact (hG a a).2 ⟨ha,eq.symm⟩
  have hfix (a : A) (ha : R a κ) : E.map (j a)=a := ((hG a a).1 (hP a ha)).2.symm
  have hSeed : E.map σ=κ := by
    apply ext R M
    intro w
    constructor
    · intro hw
      obtain ⟨y,hy,rfl⟩ := E.lift_member σ w hw
      obtain ⟨a,ha,rfl⟩ := (cut y).1 hy
      exact (hfix a ha).symm ▸ ha
    · intro hw
      have hh := (cut (j w)).2 ⟨w,hw,rfl⟩
      exact (hfix w hw) ▸ (E.mem_iff (j w) σ).2 hh
  exact ⟨hfix,hSeed,hSeed ▸ (E.mem_iff σ (j κ)).2 inside⟩

#print axioms owned_lift_fixes_literal_cut

end KaragilaYuan.SyntacticForcingModel.InternalZF
