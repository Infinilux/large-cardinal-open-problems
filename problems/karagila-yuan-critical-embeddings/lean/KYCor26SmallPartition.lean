import KYPortableMeasureTraces
import KYSyntacticInitialNoninjection

/-! Ground-owned small partitions for the small symmetric extension.
The code of the sequence of complements is constructed by Replacement,
so completeness is only applied to an internally owned sequence. -/
namespace KYGroundModel.PortableMeasure
open KaragilaYuan.InternalLos KaragilaYuan.SyntacticForcingModel
open InternalZF ZFSyntax GroundHS
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

theorem large_some_of_cover {K U D : A} (hU : CompleteMeasure R M K U)
    (hD : R D K) {n : Nat} (φ : Formula (n+2)) (env : Fin n → A)
    (exhaustive : ∀ x, R x K → ∃ j, R j D ∧ realize R φ (extend x (extend j env))) :
    ∃ j, R j D ∧ Large R K U (fun x => realize R φ (extend x (extend j env))) := by
  classical
  by_contra h
  have all (j : A) (hj : R j D) :
      Large R K U (fun x => realize R (.not φ) (extend x (extend j env))) := by
    obtain ⟨C,hC⟩ := exists_trace R M K φ (extend j env)
    exact large_not R M hU hC (fun h' => h ⟨j,hj,h'⟩)
  refine no_large_empty R M hU (large_bounded_all R M hU hD (.not φ) env all) ?_
  intro x hx hall
  obtain ⟨j,hj,hxj⟩ := exhaustive x hx
  exact hall j hj hxj

theorem small_graph_has_large_fiber {K U D F : A} (hU : CompleteMeasure R M K U)
    (hD : R D K) (hF : Graph R M F K D) :
    ∃ j, R j D ∧ Large R K U (fun x => edge R M F x j) := by
  let φ : Formula 3 := pairMemAt 2 0 1
  have read (x j : A) : realize R φ (extend x (extend j ![F])) ↔ edge R M F x j :=
    realize_pairMemAt_any R M 2 0 1 (extend x (extend j ![F]))
  obtain ⟨j,hj,hl⟩ := large_some_of_cover R M hU hD φ ![F] (fun x hx => by
    obtain ⟨j,hj,h⟩ := hF.total x hx
    exact ⟨j,hj,(read x j).2 h⟩)
  exact ⟨j,hj,large_congr R hl (fun x _ => read x j)⟩

theorem small_labeled_graph_has_large_fiber {K U D C F I : A}
    (hU : CompleteMeasure R M K U) (hD : R D K)
    (number : CodedInjection R M C D I) (hF : Graph R M F K C) :
    ∃ c, R c C ∧ Large R K U (fun x => edge R M F x c) := by
  let φ : Formula 4 := .ex ((pairMemAt 3 1 0).and (pairMemAt 4 0 2))
  have read (x j : A) : realize R φ (extend x (extend j ![F,I])) ↔
      ∃ c, edge R M F x c ∧ ordEdge R M I c j := by
    simp only [φ,realize,realize_pairMemAt_any R M,edge,ordEdge]
    rfl
  obtain ⟨j,_,hl⟩ := large_some_of_cover R M hU hD φ ![F,I] (fun x hx => by
    obtain ⟨c,hc,hxc⟩ := hF.total x hx
    obtain ⟨j,hj,hcj⟩ := number.total c hc
    exact ⟨j,hj,(read x j).2 ⟨c,hxc,hcj⟩⟩)
  obtain ⟨S,hs,hS⟩ := hl
  obtain ⟨x,hx⟩ := (hU.proper.2 _ hs).2
  obtain ⟨c,hxc,hcj⟩ := (read x j).1 ((hS x).1 hx).2
  refine ⟨c,(edge_read R M hF hxc).2,S,hs,fun y => (hS y).trans (and_congr_right fun _ => ?_)⟩
  change realize R φ (extend y (extend j ![F,I])) ↔ edge R M F y c
  rw [read]
  exact ⟨fun ⟨c',h',hc'⟩ => (number.one c' c j hc' hcj) ▸ h',
    fun h' => ⟨c,h',hcj⟩⟩

#print axioms large_some_of_cover
#print axioms small_graph_has_large_fiber
#print axioms small_labeled_graph_has_large_fiber
end KYGroundModel.PortableMeasure
