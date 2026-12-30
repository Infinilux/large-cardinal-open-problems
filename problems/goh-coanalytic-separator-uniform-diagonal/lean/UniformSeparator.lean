import Std

namespace UniformSeparator

abbrev Triple (X : Type) := X × X × X
abbrev Pred (X : Type) := X → Prop

/-- The diagonal argument on X³. The inputs are the pointclass operations
and pair semi-completeness on X³ (transported along the paper's homeomorphism).
No effective recursion or fixed point is assumed. -/
theorem uniform
    {X Y : Type}
    (G₃ : Pred (Triple X) → Prop)
    (G_Y : Pred Y → Prop)
    (cont₃ : (Triple X → Y) → Prop)
    (U : X → X → Prop) (V : X → Triple X → Prop)
    (C₀ C₁ : Pred Y)
    (u₃ : G₃ (fun z => U z.1 z.2.2))
    (vdiag : G₃ (fun z => V z.2.1 z))
    (univ₃ : ∀ H, G₃ H → ∃ b, ∀ z, V b z ↔ H z)
    (preimage : ∀ F S, cont₃ F → G_Y S → G₃ (fun z => S (F z)))
    (reduction : ∀ M N, G₃ M → G₃ N →
      ∃ P Q, G₃ P ∧ G₃ Q ∧
        (∀ z, P z → M z) ∧ (∀ z, Q z → N z) ∧
        (∀ z, ¬ (P z ∧ Q z)) ∧
        (∀ z, P z ∨ Q z ↔ M z ∨ N z))
    (semi : ∀ P Q, G₃ P → G₃ Q → (∀ z, ¬ (P z ∧ Q z)) →
      ∃ F, cont₃ F ∧ (∀ z, P z → C₀ (F z)) ∧ (∀ z, Q z → C₁ (F z))) :
    ∃ F, cont₃ F ∧ ∀ S, G_Y S →
      (∀ y, C₀ y → S y) → (∀ y, C₁ y → ¬ S y) →
      ∃ b, ∀ a x, U a x ↔ S (F (a,b,x)) := by
  obtain ⟨P,Q,hP,hQ,pm,qn,dis,cover⟩ := reduction _ _ u₃ vdiag
  obtain ⟨F,hF,fp,fq⟩ := semi P Q hP hQ dis
  refine ⟨F,hF,?_⟩
  intro S hS h₀ h₁
  obtain ⟨b,hb⟩ := univ₃ _ (preimage F S hF hS)
  refine ⟨b,?_⟩
  intro a x
  constructor
  · intro h
    rcases (cover (a,b,x)).mpr (Or.inl h) with hp | hq
    · exact h₀ _ (fp _ hp)
    · exact (hb _).mp (qn _ hq)
  · intro h
    rcases (cover (a,b,x)).mpr (Or.inr ((hb _).mpr h)) with hp | hq
    · exact pm _ hp
    · exact False.elim (h₁ _ (fq _ hq) h)

/-- The uniform family gives a single-variable reduction for every target
in the pointclass. Taking sections of continuous maps is the only extra input. -/
theorem complete_of_uniform
    {X Y : Type}
    (G₁ : Pred X → Prop) (G_Y : Pred Y → Prop)
    (cont₁ : (X → Y) → Prop) (cont₃ : (Triple X → Y) → Prop)
    (U : X → X → Prop) (C₀ C₁ : Pred Y)
    (univ₁ : ∀ A, G₁ A → ∃ a, ∀ x, U a x ↔ A x)
    (hsection : ∀ F, cont₃ F → ∀ a b, cont₁ (fun x => F (a,b,x)))
    (h : ∃ F, cont₃ F ∧ ∀ S, G_Y S →
      (∀ y, C₀ y → S y) → (∀ y, C₁ y → ¬ S y) →
      ∃ b, ∀ a x, U a x ↔ S (F (a,b,x))) :
    ∀ S, G_Y S → (∀ y, C₀ y → S y) → (∀ y, C₁ y → ¬ S y) →
      ∀ A, G₁ A → ∃ f, cont₁ f ∧ ∀ x, A x ↔ S (f x) := by
  obtain ⟨F,hF,h⟩ := h
  intro S hS h₀ h₁ A hA
  obtain ⟨b,hb⟩ := h S hS h₀ h₁
  obtain ⟨a,ha⟩ := univ₁ A hA
  exact ⟨fun x => F (a,b,x), hsection F hF a b, fun x => (ha x).symm.trans (hb a x)⟩

#print axioms uniform
#print axioms complete_of_uniform
end UniformSeparator
