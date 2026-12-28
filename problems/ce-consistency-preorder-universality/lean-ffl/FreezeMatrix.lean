import FreezeCode
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open Bootstrapping Bootstrapping.Arithmetic
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def opposingGraph : Bool → 𝚺ᴬ₁.Semisentence 2
  | true => .mkSigma “y x. y = x”
  | false => negGraph ℒₒᵣ

instance opposing_defined (b : Bool) :
    𝚺ᴬ₁-Function₁ (opposingCode (V := V) b) via opposingGraph b := .mk fun v ↦ by
  cases b <;> simp [opposingCode, opposingGraph]

noncomputable def axisGraph (b : Bool) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y e i. ∃ a, !ssnum a e i ∧ ∃ c, !(opposingGraph b) c a ∧ !ssnum y !!(⌜(provable 𝗣𝗔).val⌝) c”

instance axis_defined (b : Bool) :
    𝚺ᴬ₁-Function₂[V] (fun e i ↦ substNumeral ⌜(provable 𝗣𝗔).val⌝ (opposingCode b (substNumeral e i))) via
      axisGraph b := .mk fun v ↦ by simp [axisGraph]

noncomputable def compareGraph (b : Bool) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “q e i j. ∃ x, !(axisGraph b) x e i ∧ ∃ y, !(axisGraph b) y e j ∧ !(impGraph ℒₒᵣ) q x y”

instance compare_defined (b : Bool) :
    Bounding.HierarchySymbol.DefinedFunction
      (fun v : Fin 3 → V ↦ cmpCode b (v 0) (v 1) (v 2)) (compareGraph b) :=
  .mk fun v ↦ by simp [compareGraph, cmpCode]

/-- The positive and the negative answers to the question ‘does p certify
this comparison?’ are both expressible with Σ₁ formulas. -/
noncomputable def certYes (b : Bool) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “e i j p. ∃ q, !(compareGraph b) q e i j ∧ !(proof 𝗣𝗔).sigma p q”
noncomputable def certNo (b : Bool) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “e i j p. ∃ q, !(compareGraph b) q e i j ∧ ¬!(proof 𝗣𝗔).pi p q”

theorem cert_yes_spec (b : Bool) (v : Fin 4 → V) :
    V ⊧/v (certYes b).val ↔ Proof 𝗣𝗔 (v 3) (cmpCode b (v 0) (v 1) (v 2)) := by
  simp [certYes]
theorem cert_no_spec (b : Bool) (v : Fin 4 → V) :
    V ⊧/v (certNo b).val ↔ ¬Proof 𝗣𝗔 (v 3) (cmpCode b (v 0) (v 1) (v 2)) := by
  simp [certNo]

#print axioms cert_yes_spec
#print axioms cert_no_spec
end FFL.FirstOrder.Arithmetic.HamkinsStonestrom
