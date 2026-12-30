import KYPortableTailTargetEquality
import KYSyntacticSeedMeasure

/-! The lifted elementary map is constructed on the actual term
quotients over a fixed F and F×H. Ground condition/name transport is
used only on the image; reflection follows by the standard negation. -/

set_option Elab.async false
set_option maxHeartbeats 1650000

namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

open InternalLos InternalSeed
open KYForcingNames.Atomic (GenericOver)
open scoped Classical

universe u v w x
variable {P : Type u} {T : Type v} {A : Type w} {B : Type x} [Preorder P] [Preorder T]

structure SameHeadLift (S : Frame P A) (U : Frame (P × T) B) (F : Set P) (H : Set T) where
  tailOne : T
  tailOneIn : tailOne∈H
  names : A → B
  mapsForcing : ∀ {n : ℕ} (φ : Formula n) (p : P) (ρ : Fin n → A),
    Force S φ p ρ → Force U φ (p,tailOne) (names ∘ ρ)

section
variable (S : Frame P A) (U : Frame (P × T) B) (F : Set P) (H : Set T)
variable (hF : GenericOver (obligations S) F) (hG : GenericOver (obligations U) (F ×ˢ H))
variable (L : SameHeadLift S U F H)

theorem lift_names_truth {n : ℕ} (φ : Formula n) (ρ : Fin n → A) :
    realize (genericMem S F hF) φ (classOf S F hF ∘ ρ) ↔
      realize (genericMem U (F ×ˢ H) hG) φ (classOf U (F ×ˢ H) hG ∘ L.names ∘ ρ) := by
  have sound (ψ : Formula n) :
      realize (genericMem S F hF) ψ (classOf S F hF ∘ ρ) →
        realize (genericMem U (F ×ˢ H) hG) ψ (classOf U (F ×ˢ H) hG ∘ L.names ∘ ρ) := by
    intro h
    obtain ⟨p,hp,hφ⟩ := (truth S F hF ψ ρ).mpr h
    exact (truth U (F ×ˢ H) hG ψ (L.names ∘ ρ)).mp ⟨(p,L.tailOne),⟨hp,L.tailOneIn⟩,L.mapsForcing ψ p ρ hφ⟩
  exact ⟨sound φ,fun h => Classical.byContradiction (fun hn => sound (.not φ) hn h)⟩

include hF hG in
theorem lift_eventualEq (a b : A) :
    eventualEq S F a b ↔ eventualEq U (F ×ˢ H) (L.names a) (L.names b) := by
  have ht := lift_names_truth S U F H hF hG L (.eq 0 1) (![a,b] : Fin 2 → A)
  change (classOf S F hF a=classOf S F hF b) ↔
    (classOf U (F ×ˢ H) hG (L.names a)=classOf U (F ×ˢ H) hG (L.names b)) at ht
  exact ((classOf_eq S F hF a b).symm.trans ht).trans (classOf_eq U (F ×ˢ H) hG _ _)

def actualLiftQuotient : GenericModel S F hF → GenericModel U (F ×ˢ H) hG :=
  Quotient.map L.names (fun a b h => (lift_eventualEq S U F H hF hG L a b).mp h)

theorem actualLiftQuotient_class (a : A) :
    actualLiftQuotient S U F H hF hG L (classOf S F hF a)=classOf U (F ×ˢ H) hG (L.names a) := rfl

theorem exact_elementary_lift :
    InternalSeed.Elementary (genericMem S F hF) (genericMem U (F ×ˢ H) hG)
      (actualLiftQuotient S U F H hF hG L) := by
  intro n φ ρ
  have reps (i : Fin n) : ∃ a, classOf S F hF a=ρ i := by
    refine Quotient.inductionOn (ρ i) (fun a => ?_)
    exact ⟨a,rfl⟩
  let ρ' (i : Fin n) := Classical.choose (reps i)
  have hρ' : classOf S F hF ∘ ρ'=ρ :=
    funext fun i => Classical.choose_spec (reps i)
  have hρG : classOf U (F ×ˢ H) hG ∘ L.names ∘ ρ' =
      actualLiftQuotient S U F H hF hG L ∘ ρ := by
    funext i
    change classOf U (F ×ˢ H) hG (L.names (ρ' i)) = actualLiftQuotient S U F H hF hG L (ρ i)
    rw [← Classical.choose_spec (reps i)]
    rfl
  have h := lift_names_truth S U F H hF hG L φ ρ'
  rw [hρ',hρG] at h
  exact h.symm

theorem lift_values_via_exact_slice (slice : B → A)
    (heq : ∀ a b, eventualEq U (F ×ˢ H) a b ↔ eventualEq S F (slice a) (slice b))
    (a : A) :
    evalSlice S U F (F ×ˢ H) hF hG slice (fun x y => (heq x y).mp)
      (actualLiftQuotient S U F H hF hG L (classOf S F hF a)) =
        classOf S F hF (slice (L.names a)) := rfl

#print axioms exact_elementary_lift
#print axioms lift_values_via_exact_slice
end
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableTail

