import KYPortableMeasureTraces
import KYSyntacticInitialNoninjection

namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF ZFSyntax GroundHS
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem complete_nonprincipal_ordinal_initial {K U : A}
    (hK : CodedOrdinal R K) (hU : CompleteMeasure R M K U) :
    CodedInitial R M K := by
  refine ⟨hK,?_⟩
  rintro β hβ ⟨g,hg⟩
  let φ : Formula 3 := .not (pairMemAt 2 1 0)
  have read (x i : A) : realize R φ (extend x (extend i ![g])) ↔ ¬ ordEdge R M g i x := by
    simp only [φ,realize,realize_pairMemAt_any R M,ordEdge]
    rfl
  have parts (i : A) (hi : R i β) : Large R K U (fun x => realize R φ (extend x (extend i ![g]))) := by
    obtain ⟨y,hy,he⟩ := hg.total i hi
    exact large_congr R (hU.nonprincipal y hy) (fun x _ =>
      ⟨fun hne => (read x i).2 (fun hx => hne (hg.single i x y hx he)),
        fun h heq => (read x i).1 h (heq.symm ▸ he)⟩)
  refine no_large_empty R M hU (large_bounded_all R M hU hβ φ ![g] parts) ?_
  intro x hx all
  obtain ⟨i,hi,hix⟩ := hg.onto x hx
  exact (read x i).1 (all i hi) hix

#print axioms complete_nonprincipal_ordinal_initial
end KYGroundModel.PortableMeasure
