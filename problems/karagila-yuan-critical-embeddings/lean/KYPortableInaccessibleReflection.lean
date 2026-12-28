import KYPortableStageTail
import KYSyntacticSeedMeasure

/-! Reflect target inaccessibility of the literal seed back to
cofinal inaccessibles strictly below the source measurable. -/
namespace KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
open InternalLos InternalZF InternalSeed
open KYGroundModel GroundOrbit ZFSyntax
open PriorEastonStages (inaccessibleAt)
open UltrapowerSentence (boundedEx)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 750000
universe u v
variable {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop)

def inaccessibleInterval : Formula 3 :=
  boundedEx 0 ((Formula.mem 2 0).and (inaccessibleAt 3 0))

theorem realize_inaccessibleInterval {T : Type*} (r : T → T → Prop)
    (K x ω : T) :
    realize r inaccessibleInterval (![K,x,ω] : Fin 3 → T) ↔
      ∃ a, r a K ∧ r x a ∧ IsInaccessible r ω a := by
  simp only [inaccessibleInterval,realize_model_boundedEx r,realize]
  apply exists_congr
  intro a
  let ρ : Fin 4 → T := extend a ![K,x,ω]
  change r a K ∧ (r x a ∧ realize r (inaccessibleAt 3 0) ρ) ↔
    r a K ∧ r x a ∧ realize r (inaccessibleAt 0 1) ![ω,a]
  let pm : Fin 2 → Fin 4 := ![3,0]
  have code : relabel pm (inaccessibleAt 0 1) = inaccessibleAt 3 0 := rfl
  rw [← code,realize_relabel]
  have he : ρ ∘ pm = (![ω,a] : Fin 2 → T) := by funext i; fin_cases i <;> rfl
  rw [he]

theorem source_inaccessibles_cofinal_of_target (j : A → B) (jElem : Elementary R S j)
    {K ω : A} {k : B} (under : S k (j K)) (hki : IsInaccessible S (j ω) k)
    (fixBelow : ∀ x, R x K → S (j x) k) :
    ∀ x, R x K → ∃ a, R a K ∧ R x a ∧ IsInaccessible R ω a := by
  intro x hx
  have he : j ∘ (![K,x,ω] : Fin 3 → A) = (![j K,j x,j ω] : Fin 3 → B) := by
    funext t
    fin_cases t <;> rfl
  apply (realize_inaccessibleInterval R K x ω).1
  apply (jElem inaccessibleInterval ![K,x,ω]).1
  rw [he]
  exact (realize_inaccessibleInterval S (j K) (j x) (j ω)).2 ⟨k,under,fixBelow x hx,hki⟩

#print axioms source_inaccessibles_cofinal_of_target
end KaragilaYuan.SyntacticForcingModel.InternalAtomic.PortableEaston
