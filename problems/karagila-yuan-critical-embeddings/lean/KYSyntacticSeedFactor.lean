import KYSyntacticSeedMeasure
import Mathlib.Tactic.FinCases

set_option Elab.async false
set_option maxHeartbeats 500000

/-! Portable seed-factor equations for actual internally coded functions.
Both quotient atoms are read from the same model-owned seed measure, and
the target comparison is on genuine values of j(f) at the seed. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalSeed
open InternalLos InternalZF
open KYGroundModel ZFSyntax
open KYGroundModel.GroundHS (pairMemAt)

universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (Z : WModelOfZF R)
variable (S : B → B → Prop) (Y : WModelOfZF S) (j : A → B)
variable (elementary : Elementary R S j)

def equalFiber : Formula 3 :=
  .ex (.and (pairMemAt 2 1 0) (pairMemAt 3 1 0))

def memberFiber : Formula 3 :=
  .ex (.ex (.and (pairMemAt 3 2 1) (.and (pairMemAt 4 2 0) (.mem 1 0))))

theorem realize_equalFiber (f g i : A) :
    realize R equalFiber (extend i (![f,g] : Fin 2 → A)) ↔
      ∃ a, Edge R Z f i a ∧ Edge R Z g i a := by
  simp only [equalFiber,realize,realize_pairMemAt_any R Z,Edge]
  rfl

theorem realize_memberFiber (f g i : A) :
    realize R memberFiber (extend i (![f,g] : Fin 2 → A)) ↔
      ∃ a b, Edge R Z f i a ∧ Edge R Z g i b ∧ R a b := by
  simp only [memberFiber,realize,realize_pairMemAt_any R Z,Edge]
  rfl

theorem owned_equalFiber (K f g : A) :
    ∃ a, ∀ i, R i a ↔ R i K ∧ ∃ v, Edge R Z f i v ∧ Edge R Z g i v :=
  sepExists R Z K ⟨2,equalFiber,![f,g],realize_equalFiber R Z f g⟩

theorem owned_memberFiber (K f g : A) :
    ∃ a, ∀ i, R i a ↔ R i K ∧ ∃ x y, Edge R Z f i x ∧ Edge R Z g i y ∧ R x y :=
  sepExists R Z K ⟨2,memberFiber,![f,g],realize_memberFiber R Z f g⟩

include elementary in
theorem factor_eq_iff_seedLarge (K U f g tf tg E : A) (σ x y : B)
    (hin : S σ (j K))
    (hU : ∀ a, R a U ↔ sub R a K ∧ S σ (j a))
    (hf : FunctionCode R Z f K tf) (hg : FunctionCode R Z g K tg)
    (hvalf : Edge S Y (j f) σ x) (hvalg : Edge S Y (j g) σ y)
    (hE : ∀ i, R i E ↔ R i K ∧ ∃ v, Edge R Z f i v ∧ Edge R Z g i v) :
    x=y ↔ R E U := by
  have subset : sub R E K := fun i hi => ((hE i).1 hi).1
  have e := trace_map R S j elementary K E equalFiber ![f,g]
    (fun i => (hE i).trans (Iff.rfl.and (realize_equalFiber R Z f g i).symm)) σ
  have envMap : (j ∘ (![f,g] : Fin 2 → A)) = (![j f,j g] : Fin 2 → B) := by
    funext i
    fin_cases i <;> rfl
  have right : R E U ↔ ∃ a : B, Edge S Y (j f) σ a ∧ Edge S Y (j g) σ a := by
    calc
      R E U ↔ S σ (j E) := (hU E).trans (and_iff_right subset)
      _ ↔ realize S equalFiber (extend σ (j ∘ (![f,g] : Fin 2 → A))) :=
        e.trans (and_iff_right hin)
      _ ↔ realize S equalFiber (extend σ (![j f,j g] : Fin 2 → B)) := by rw [envMap]
      _ ↔ _ := realize_equalFiber S Y (j f) (j g) σ
  have f' := (function_map R Z S Y j elementary f K tf).2 hf
  have g' := (function_map R Z S Y j elementary g K tg).2 hg
  exact ⟨fun h => right.2 ⟨x,hvalf,h.symm ▸ hvalg⟩,fun h => by
    obtain ⟨v,hv,hv'⟩ := right.1 h
    exact (f'.single σ x v hvalf hv).trans (g'.single σ v y hv' hvalg)⟩

include elementary in
theorem factor_mem_iff_seedLarge (K U f g tf tg E : A) (σ x y : B)
    (hin : S σ (j K))
    (hU : ∀ a, R a U ↔ sub R a K ∧ S σ (j a))
    (hf : FunctionCode R Z f K tf) (hg : FunctionCode R Z g K tg)
    (hvalf : Edge S Y (j f) σ x) (hvalg : Edge S Y (j g) σ y)
    (hE : ∀ i, R i E ↔ R i K ∧ ∃ a b, Edge R Z f i a ∧ Edge R Z g i b ∧ R a b) :
    S x y ↔ R E U := by
  have subset : sub R E K := fun i hi => ((hE i).1 hi).1
  have e := trace_map R S j elementary K E memberFiber ![f,g]
    (fun i => (hE i).trans (Iff.rfl.and (realize_memberFiber R Z f g i).symm)) σ
  have envMap : (j ∘ (![f,g] : Fin 2 → A)) = (![j f,j g] : Fin 2 → B) := by
    funext i
    fin_cases i <;> rfl
  have right : R E U ↔ ∃ a b : B, Edge S Y (j f) σ a ∧ Edge S Y (j g) σ b ∧ S a b := by
    calc
      R E U ↔ S σ (j E) := (hU E).trans (and_iff_right subset)
      _ ↔ realize S memberFiber (extend σ (j ∘ (![f,g] : Fin 2 → A))) :=
        e.trans (and_iff_right hin)
      _ ↔ realize S memberFiber (extend σ (![j f,j g] : Fin 2 → B)) := by rw [envMap]
      _ ↔ _ := realize_memberFiber S Y (j f) (j g) σ
  have f' := (function_map R Z S Y j elementary f K tf).2 hf
  have g' := (function_map R Z S Y j elementary g K tg).2 hg
  exact ⟨fun h => right.2 ⟨x,y,hvalf,hvalg,h⟩,fun h => by
    obtain ⟨a,b,ha,hb,hm⟩ := right.1 h
    exact (f'.single σ a x ha hvalf) ▸ (g'.single σ b y hb hvalg) ▸ hm⟩

#print axioms factor_eq_iff_seedLarge
#print axioms factor_mem_iff_seedLarge
end KaragilaYuan.SyntacticForcingModel.InternalSeed
